//! SM3 (GB/T 32905-2016; English text in draft-sca-cfrg-sm3-02, whose section numbers are used
//! here). SM3 pads messages exactly like SHA-256 and outputs its state big-endian.

use crate::md::{be_bit_len, load_block, tail};
use crate::sha256::{be_word, digest_bytes};

/// The initial value IV (section 4.1).
pub const IV: [u32; 8] = [
    0x7380166f, 0x4914b2b9, 0x172442d7, 0xda8a0600, 0xa96f30bc, 0x163138aa, 0xe38dee4d, 0xb0fb0e4e,
];

/// The constant T_j (section 4.2).
pub fn t(j: usize) -> u32 {
    if j < 16 {
        0x79cc4519
    } else {
        0x7a879d8a
    }
}

/// The Boolean function FF_j (section 4.3).
pub fn ff(j: usize, x: u32, y: u32, z: u32) -> u32 {
    if j < 16 {
        x ^ y ^ z
    } else {
        (x & y) | (x & z) | (y & z)
    }
}

/// The Boolean function GG_j (section 4.3).
pub fn gg(j: usize, x: u32, y: u32, z: u32) -> u32 {
    if j < 16 {
        x ^ y ^ z
    } else {
        (x & y) | (!x & z)
    }
}

/// The permutation P₀ (section 4.4).
pub fn p0(x: u32) -> u32 {
    x ^ x.rotate_left(9) ^ x.rotate_left(17)
}

/// The permutation P₁ (section 4.4).
pub fn p1(x: u32) -> u32 {
    x ^ x.rotate_left(15) ^ x.rotate_left(23)
}

/// Message expansion W₀ … W₆₇ (section 5.3.2); W'_j is W_j ⊕ W_{j+4}.
pub fn expand(block: &[u8; 64]) -> [u32; 68] {
    let mut w = [0u32; 68];
    let mut i = 0;
    while i < 16 {
        w[i] = be_word(block, i);
        i += 1;
    }
    while i < 68 {
        w[i] = p1(w[i - 16] ^ w[i - 9] ^ w[i - 3].rotate_left(15)) ^ w[i - 13].rotate_left(7) ^ w[i - 6];
        i += 1;
    }
    w
}

/// Round `j` of the compression function on A … H with W_j and W'_j (section 5.3.3).
pub fn round(v: [u32; 8], j: usize, w: u32, w1: u32) -> [u32; 8] {
    let a12 = v[0].rotate_left(12);
    let ss1 = a12.wrapping_add(v[4]).wrapping_add(t(j).rotate_left((j % 32) as u32)).rotate_left(7);
    let tt1 = ff(j, v[0], v[1], v[2]).wrapping_add(v[3]).wrapping_add(ss1 ^ a12).wrapping_add(w1);
    let tt2 = gg(j, v[4], v[5], v[6]).wrapping_add(v[7]).wrapping_add(ss1).wrapping_add(w);
    [tt1, v[0], v[1].rotate_left(9), v[2], p0(tt2), v[4], v[5].rotate_left(19), v[6]]
}

/// The compression function CF (section 5.3.3): 64 rounds, then V ⊕ ABCDEFGH.
pub fn compress(state: [u32; 8], block: &[u8; 64]) -> [u32; 8] {
    let w = expand(block);
    let mut v = state;
    let mut j = 0;
    while j < 64 {
        v = round(v, j, w[j], w[j] ^ w[j + 4]);
        j += 1;
    }
    let mut out = state;
    let mut k = 0;
    while k < 8 {
        out[k] = state[k] ^ v[k];
        k += 1;
    }
    out
}

/// Compresses every full 64-byte block of `msg` and returns the state and the number of bytes used.
pub fn absorb(msg: &[u8]) -> ([u32; 8], usize) {
    let mut state = IV;
    let mut off = 0;
    while msg.len() - off >= 64 {
        let block = load_block(msg, off);
        state = compress(state, &block);
        off += 64;
    }
    (state, off)
}

/// SM3 of a message whose length in bits fits in 64 bits (section 5).
pub fn sm3(msg: &[u8]) -> [u8; 32] {
    let (state, off) = absorb(msg);
    let (last, extra, two) = tail(msg, off, be_bit_len(msg.len()));
    let state = compress(state, &last);
    if two {
        digest_bytes(compress(state, &extra))
    } else {
        digest_bytes(state)
    }
}
