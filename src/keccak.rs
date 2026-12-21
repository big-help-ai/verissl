//! The Keccak-f[1600] permutation and the sponge built on it (FIPS 202), with a rate, a domain
//! byte and an output length. That covers SHA3-224/256/384/512 (domain 0x06), SHAKE128/256 (0x1F,
//! any output length), the original Keccak (0x01) and OpenSSL's KECCAK-KMAC digests (0x04, any
//! output length). Lanes are indexed x + 5y and read little-endian.

use alloc::vec::Vec;

use crate::poly1305::load_le;

/// The round constants RC[0] … RC[23] (FIPS 202 section 3.2.5, algorithms 5 and 6).
pub const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

/// The ρ rotation offset of lane x + 5y (FIPS 202 section 3.2.2, algorithm 2).
pub const ROT: [u32; 25] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];

/// θ (section 3.2.1): each lane XOR the parities of two neighbouring columns.
pub fn theta(a: [u64; 25]) -> [u64; 25] {
    let mut c = [0u64; 5];
    let mut x = 0;
    while x < 5 {
        c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        x += 1;
    }
    let mut out = [0u64; 25];
    let mut j = 0;
    while j < 25 {
        out[j] = a[j] ^ c[(j + 4) % 5] ^ c[(j + 1) % 5].rotate_left(1);
        j += 1;
    }
    out
}

/// ρ then π (sections 3.2.2 and 3.2.3): lane x + 5y of the result is lane (x + 3y) mod 5 + 5x of
/// the input, rotated by that lane's offset.
pub fn rho_pi(a: [u64; 25]) -> [u64; 25] {
    let mut out = [0u64; 25];
    let mut j = 0;
    while j < 25 {
        let x = j % 5;
        let src = (x + 3 * (j / 5)) % 5 + 5 * x;
        out[j] = a[src].rotate_left(ROT[src]);
        j += 1;
    }
    out
}

/// χ (section 3.2.4).
pub fn chi(a: [u64; 25]) -> [u64; 25] {
    let mut out = [0u64; 25];
    let mut j = 0;
    while j < 25 {
        let x = j % 5;
        let row = j - x;
        out[j] = a[j] ^ (!a[row + (x + 1) % 5] & a[row + (x + 2) % 5]);
        j += 1;
    }
    out
}

/// Keccak-f[1600] = Keccak-p[1600, 24] (section 3.3): 24 rounds of θ, ρ, π, χ, ι.
pub fn permute(a: [u64; 25]) -> [u64; 25] {
    let mut s = a;
    let mut i = 0;
    while i < 24 {
        let mut t = chi(rho_pi(theta(s)));
        t[0] ^= RC[i];
        s = t;
        i += 1;
    }
    s
}

/// XORs the `rate` bytes of `b` from `off` into the first lanes of the state (`rate` a multiple
/// of 8, at most 200).
pub fn xor_block(s: [u64; 25], b: &[u8], off: usize, rate: usize) -> [u64; 25] {
    let mut out = s;
    let mut i = 0;
    while i < rate / 8 {
        out[i] = s[i] ^ (load_le(b, off + 8 * i, 8) as u64);
        i += 1;
    }
    out
}

/// The last block: the remaining message bytes, the domain byte, zeros, and 0x80 in the last byte
/// (FIPS 202 appendix B.2; pad10*1 after the domain bits).
pub fn last_block(msg: &[u8], off: usize, rate: usize, ds: u8) -> [u8; 200] {
    let mut b = [0u8; 200];
    let mut i = 0;
    while i < msg.len() - off {
        b[i] = msg[off + i];
        i += 1;
    }
    b[msg.len() - off] = ds;
    b[rate - 1] ^= 0x80;
    b
}

/// The state for output byte `k`: permuted again at the start of every block after the first.
pub fn squeeze_state(s: [u64; 25], k: usize, rate: usize) -> [u64; 25] {
    if k > 0 && k % rate == 0 {
        permute(s)
    } else {
        s
    }
}

/// Byte `p` of the state, lanes little-endian.
pub fn state_byte(s: &[u64; 25], p: usize) -> u8 {
    (s[p / 8] >> (8 * (p % 8))) as u8
}

/// The sponge with rate `rate` bytes (a multiple of 8, at most 200), domain byte `ds` (below 0x80)
/// and `outlen` output bytes (FIPS 202 section 4, algorithm 8).
pub fn keccak(rate: usize, ds: u8, msg: &[u8], outlen: usize) -> Vec<u8> {
    let mut s = [0u64; 25];
    let mut off = 0;
    while msg.len() - off >= rate {
        s = permute(xor_block(s, msg, off, rate));
        off += rate;
    }
    s = permute(xor_block(s, &last_block(msg, off, rate, ds), 0, rate));
    let mut out = Vec::new();
    let mut k = 0;
    while k < outlen {
        s = squeeze_state(s, k, rate);
        out.push(state_byte(&s, k % rate));
        k += 1;
    }
    out
}
