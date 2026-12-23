//! BLAKE2b (RFC 7693) with an optional key of up to 64 bytes, a 16-byte salt and a 16-byte
//! personalization string (the parameter block of the BLAKE2 paper, section 2.8), and any output
//! length from 1 to 64 bytes. This covers OpenSSL's BLAKE2B-512 digest (with its `size` parameter)
//! and its BLAKE2BMAC (`key`, `salt`, `custom` and `size`). The structure is BLAKE2s's
//! (`blake2s.rs`) with 64-bit words, 128-byte blocks, 12 rounds and rotations 32, 24, 16, 63.

use alloc::vec::Vec;

use crate::bytes::{append, append_prefix};
use crate::poly1305::load_le;

/// The initialization vector (RFC 7693 section 2.6; SHA-512's initial hash value).
pub const IV: [u64; 8] = [
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
];

/// The message schedule permutations σ₀ … σ₉ (RFC 7693 section 2.7), row after row.
pub const SIGMA: [usize; 160] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, //
    14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3, //
    11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4, //
    7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8, //
    9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13, //
    2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9, //
    12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11, //
    13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10, //
    6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5, //
    10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0,
];

/// The mixing function G on four words with message words x and y (section 3.1).
pub fn mix(a: u64, b: u64, c: u64, d: u64, x: u64, y: u64) -> (u64, u64, u64, u64) {
    let a = a.wrapping_add(b).wrapping_add(x);
    let d = (d ^ a).rotate_right(32);
    let c = c.wrapping_add(d);
    let b = (b ^ c).rotate_right(24);
    let a = a.wrapping_add(b).wrapping_add(y);
    let d = (d ^ a).rotate_right(16);
    let c = c.wrapping_add(d);
    let b = (b ^ c).rotate_right(63);
    (a, b, c, d)
}

/// G(v, a, b, c, d, x, y) on the work vector.
pub fn g(mut v: [u64; 16], a: usize, b: usize, c: usize, d: usize, x: u64, y: u64) -> [u64; 16] {
    let (va, vb, vc, vd) = mix(v[a], v[b], v[c], v[d], x, y);
    v[a] = va;
    v[b] = vb;
    v[c] = vc;
    v[d] = vd;
    v
}

/// The message words in the order σ[r mod 10] picks them (section 3.2).
pub fn permute(m: &[u64; 16], r: usize) -> [u64; 16] {
    let s = 16 * (r % 10);
    let mut p = [0u64; 16];
    let mut k = 0;
    while k < 16 {
        p[k] = m[SIGMA[s + k]];
        k += 1;
    }
    p
}

/// The four column steps of a round, with the permuted message words `p` (section 3.2).
pub fn columns(v: [u64; 16], p: &[u64; 16]) -> [u64; 16] {
    let v = g(v, 0, 4, 8, 12, p[0], p[1]);
    let v = g(v, 1, 5, 9, 13, p[2], p[3]);
    let v = g(v, 2, 6, 10, 14, p[4], p[5]);
    g(v, 3, 7, 11, 15, p[6], p[7])
}

/// The four diagonal steps of a round.
pub fn diagonals(v: [u64; 16], p: &[u64; 16]) -> [u64; 16] {
    let v = g(v, 0, 5, 10, 15, p[8], p[9]);
    let v = g(v, 1, 6, 11, 12, p[10], p[11]);
    let v = g(v, 2, 7, 8, 13, p[12], p[13]);
    g(v, 3, 4, 9, 14, p[14], p[15])
}

/// The 16 little-endian message words of a block.
pub fn message(block: &[u8; 128]) -> [u64; 16] {
    let mut m = [0u64; 16];
    let mut i = 0;
    while i < 16 {
        m[i] = load_le(block, 8 * i, 8) as u64;
        i += 1;
    }
    m
}

/// Copies the 128 bytes of `msg` starting at `off` into a block.
pub fn load_block(msg: &[u8], off: usize) -> [u8; 128] {
    let mut block = [0u8; 128];
    let mut i = 0;
    while i < 128 {
        block[i] = msg[off + i];
        i += 1;
    }
    block
}

/// The work vector at the start of F: h, IV, with the byte count t (whose high 64 bits are zero
/// here) and the final flag mixed in.
pub fn start(h: [u64; 8], t: u64, last: bool) -> [u64; 16] {
    [
        h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7],
        IV[0], IV[1], IV[2], IV[3],
        IV[4] ^ t,
        IV[5],
        if last { IV[6] ^ 0xffffffffffffffff } else { IV[6] },
        IV[7],
    ]
}

/// The compression function F (section 3.2); BLAKE2b has 12 rounds.
pub fn compress(h: [u64; 8], block: &[u8; 128], t: u64, last: bool) -> [u64; 8] {
    let m = message(block);
    let mut v = start(h, t, last);
    let mut r = 0;
    while r < 12 {
        let p = permute(&m, r);
        v = diagonals(columns(v, &p), &p);
        r += 1;
    }
    let mut out = h;
    let mut i = 0;
    while i < 8 {
        out[i] = h[i] ^ v[i] ^ v[i + 8];
        i += 1;
    }
    out
}

/// The initial state: IV with the parameter block (digest length, key length, fanout 1, depth 1,
/// salt, personalization) XORed in.
pub fn init(kk: usize, nn: usize, salt: &[u8; 16], personal: &[u8; 16]) -> [u64; 8] {
    [
        IV[0] ^ 0x01010000 ^ ((kk as u64) << 8) ^ (nn as u64),
        IV[1],
        IV[2],
        IV[3],
        IV[4] ^ (load_le(salt, 0, 8) as u64),
        IV[5] ^ (load_le(salt, 8, 8) as u64),
        IV[6] ^ (load_le(personal, 0, 8) as u64),
        IV[7] ^ (load_le(personal, 8, 8) as u64),
    ]
}

/// The last block: the bytes of `data` from `off` (at most 128), padded with zeros.
pub fn last_block(data: &[u8], off: usize) -> [u8; 128] {
    let mut b = [0u8; 128];
    let mut i = 0;
    while i < data.len() - off {
        b[i] = data[off + i];
        i += 1;
    }
    b
}

/// Compresses the padded data blocks: every block but the last, then the last one with the final
/// flag and the total byte count (section 3.3).
pub fn absorb(h: [u64; 8], data: &[u8]) -> [u64; 8] {
    let dd = if data.len() == 0 { 1 } else { (data.len() + 127) / 128 };
    let mut s = h;
    let mut i = 0;
    while i + 1 < dd {
        s = compress(s, &load_block(data, 128 * i), (128 * (i + 1)) as u64, false);
        i += 1;
    }
    compress(s, &last_block(data, 128 * (dd - 1)), data.len() as u64, true)
}

/// The 8 state words as 64 little-endian bytes.
pub fn le_bytes(h: [u64; 8]) -> [u8; 64] {
    let mut out = [0u8; 64];
    let mut k = 0;
    while k < 64 {
        out[k] = (h[k / 8] >> (8 * (k % 8))) as u8;
        k += 1;
    }
    out
}

/// BLAKE2b of `msg` with `key` (at most 64 bytes, empty for the unkeyed hash), `salt` and
/// `personal`, giving `nn` bytes (1 to 64).
pub fn blake2b(key: &[u8], salt: &[u8; 16], personal: &[u8; 16], nn: usize, msg: &[u8]) -> Vec<u8> {
    let kk = key.len();
    let mut kb = [0u8; 128];
    let mut i = 0;
    while i < kk {
        kb[i] = key[i];
        i += 1;
    }
    let data = append(append_prefix(Vec::new(), &kb, if kk > 0 { 128 } else { 0 }), msg);
    let h = absorb(init(kk, nn, salt, personal), &data);
    append_prefix(Vec::new(), &le_bytes(h), nn)
}
