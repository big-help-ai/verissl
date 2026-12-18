//! MD5 (RFC 1321). MD5 is broken for collision resistance and is here because OpenSSL still offers
//! it for legacy uses such as checksums and old protocols.

use crate::chacha20::le_word;
use crate::md::{le_bit_len, load_block, tail};

/// The initial buffer A, B, C, D (section 3.3).
pub const H0: [u32; 4] = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476];

/// T[1] … T[64] (section 3.4): the integer part of 4294967296 · |sin(i)|.
pub const T: [u32; 64] = [
    0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
    0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
    0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
    0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed, 0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
    0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
    0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
    0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
    0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391,
];

/// The message word each of the 64 steps reads (the k in the RFC's [abcd k s i]).
pub const K: [usize; 64] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, //
    1, 6, 11, 0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, //
    5, 8, 11, 14, 1, 4, 7, 10, 13, 0, 3, 6, 9, 12, 15, 2, //
    0, 7, 14, 5, 12, 3, 10, 1, 8, 15, 6, 13, 4, 11, 2, 9,
];

/// The rotation of each step (the s in the RFC's [abcd k s i]).
pub const S: [u32; 64] = [
    7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, //
    5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20, //
    4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, //
    6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21,
];

/// The auxiliary function of step `i`: F, G, H or I (section 3.4).
pub fn aux(i: usize, x: u32, y: u32, z: u32) -> u32 {
    if i < 16 {
        (x & y) | (!x & z)
    } else if i < 32 {
        (x & z) | (y & !z)
    } else if i < 48 {
        x ^ y ^ z
    } else {
        y ^ (x | !z)
    }
}

/// Step `i` on the buffer (a, b, c, d) with message word `x`: a = b + ((a + aux(b, c, d) + x + T[i])
/// <<< s), after which the registers rotate so the next step updates the old d.
pub fn step(v: [u32; 4], i: usize, x: u32) -> [u32; 4] {
    let t = v[0].wrapping_add(aux(i, v[1], v[2], v[3])).wrapping_add(x).wrapping_add(T[i]);
    [v[3], v[1].wrapping_add(t.rotate_left(S[i])), v[1], v[2]]
}

/// Processes one 64-byte block (section 3.4).
pub fn compress(state: [u32; 4], block: &[u8; 64]) -> [u32; 4] {
    let mut v = state;
    let mut i = 0;
    while i < 64 {
        v = step(v, i, le_word(block, K[i]));
        i += 1;
    }
    let mut out = state;
    let mut j = 0;
    while j < 4 {
        out[j] = state[j].wrapping_add(v[j]);
        j += 1;
    }
    out
}

/// Compresses every full 64-byte block of `msg` and returns the state and the number of bytes used.
pub fn absorb(msg: &[u8]) -> ([u32; 4], usize) {
    let mut state = H0;
    let mut off = 0;
    while msg.len() - off >= 64 {
        let block = load_block(msg, off);
        state = compress(state, &block);
        off += 64;
    }
    (state, off)
}

/// Writes the 4 buffer words as 16 little-endian bytes (section 3.5).
pub fn digest_bytes(state: [u32; 4]) -> [u8; 16] {
    let mut out = [0u8; 16];
    let mut i = 0;
    while i < 4 {
        let x = state[i];
        out[4 * i] = x as u8;
        out[4 * i + 1] = (x >> 8) as u8;
        out[4 * i + 2] = (x >> 16) as u8;
        out[4 * i + 3] = (x >> 24) as u8;
        i += 1;
    }
    out
}

/// MD5 of a message whose length in bits fits in 64 bits.
pub fn md5(msg: &[u8]) -> [u8; 16] {
    let (state, off) = absorb(msg);
    let (last, extra, two) = tail(msg, off, le_bit_len(msg.len()));
    let state = compress(state, &last);
    if two {
        digest_bytes(compress(state, &extra))
    } else {
        digest_bytes(state)
    }
}
