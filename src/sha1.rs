//! SHA-1 (FIPS 180-4, section 6.1). SHA-1 is broken for collision resistance and is here because
//! OpenSSL still offers it for legacy uses such as checking old signatures and HMAC-SHA1.

use crate::md::{be_bit_len, load_block, tail};
use crate::sha256::{be_word, ch, maj};

/// The initial hash value H⁽⁰⁾ (FIPS 180-4, section 5.3.1).
pub const H0: [u32; 5] = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0];

pub fn parity(x: u32, y: u32, z: u32) -> u32 {
    x ^ y ^ z
}

/// The function f_t (FIPS 180-4, section 4.1.1).
pub fn f(t: usize, x: u32, y: u32, z: u32) -> u32 {
    if t < 20 {
        ch(x, y, z)
    } else if t < 40 {
        parity(x, y, z)
    } else if t < 60 {
        maj(x, y, z)
    } else {
        parity(x, y, z)
    }
}

/// The constant K_t (FIPS 180-4, section 4.2.1).
pub fn k(t: usize) -> u32 {
    if t < 20 {
        0x5a827999
    } else if t < 40 {
        0x6ed9eba1
    } else if t < 60 {
        0x8f1bbcdc
    } else {
        0xca62c1d6
    }
}

/// The message schedule W₀ … W₇₉ (FIPS 180-4, section 6.1.2, step 1).
pub fn schedule(block: &[u8; 64]) -> [u32; 80] {
    let mut w = [0u32; 80];
    let mut i = 0;
    while i < 16 {
        w[i] = be_word(block, i);
        i += 1;
    }
    while i < 80 {
        w[i] = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
        i += 1;
    }
    w
}

/// Round `t` on the working variables a … e (FIPS 180-4, section 6.1.2, step 3).
pub fn round(s: [u32; 5], t: usize, w: u32) -> [u32; 5] {
    let tt = s[0]
        .rotate_left(5)
        .wrapping_add(f(t, s[1], s[2], s[3]))
        .wrapping_add(s[4])
        .wrapping_add(k(t))
        .wrapping_add(w);
    [tt, s[0], s[1].rotate_left(30), s[2], s[3]]
}

/// Processes one 64-byte block into the hash state (FIPS 180-4, section 6.1.2).
pub fn compress(state: [u32; 5], block: &[u8; 64]) -> [u32; 5] {
    let w = schedule(block);
    let mut s = state;
    let mut i = 0;
    while i < 80 {
        s = round(s, i, w[i]);
        i += 1;
    }
    let mut out = state;
    let mut j = 0;
    while j < 5 {
        out[j] = state[j].wrapping_add(s[j]);
        j += 1;
    }
    out
}

/// Compresses every full 64-byte block of `msg` and returns the state and the number of bytes used.
pub fn absorb(msg: &[u8]) -> ([u32; 5], usize) {
    let mut state = H0;
    let mut off = 0;
    while msg.len() - off >= 64 {
        let block = load_block(msg, off);
        state = compress(state, &block);
        off += 64;
    }
    (state, off)
}

/// Writes the 5 state words as 20 big-endian bytes.
pub fn digest_bytes(state: [u32; 5]) -> [u8; 20] {
    let mut out = [0u8; 20];
    let mut i = 0;
    while i < 5 {
        let x = state[i];
        out[4 * i] = (x >> 24) as u8;
        out[4 * i + 1] = (x >> 16) as u8;
        out[4 * i + 2] = (x >> 8) as u8;
        out[4 * i + 3] = x as u8;
        i += 1;
    }
    out
}

/// SHA-1 of a message whose length in bits fits in 64 bits (FIPS 180-4, sections 5.1.1 and 6.1).
pub fn sha1(msg: &[u8]) -> [u8; 20] {
    let (state, off) = absorb(msg);
    let (last, extra, two) = tail(msg, off, be_bit_len(msg.len()));
    let state = compress(state, &last);
    if two {
        digest_bytes(compress(state, &extra))
    } else {
        digest_bytes(state)
    }
}
