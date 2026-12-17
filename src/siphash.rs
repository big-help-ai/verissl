//! SipHash (Aumasson and Bernstein, "SipHash: a fast short-input PRF", INDOCRYPT 2012) with any
//! number of compression rounds `c` and finalization rounds `d`, and 8- or 16-byte output, as
//! OpenSSL's SIPHASH MAC provides. SipHash-2-4 is `c = 2`, `d = 4`. The 16-byte output follows the
//! authors' reference implementation.

use crate::poly1305::load_le;

/// One SipRound on v₀ … v₃ (section 2.1).
pub fn sip_round(v: [u64; 4]) -> [u64; 4] {
    let v0 = v[0].wrapping_add(v[1]);
    let v1 = v[1].rotate_left(13) ^ v0;
    let v0 = v0.rotate_left(32);
    let v2 = v[2].wrapping_add(v[3]);
    let v3 = v[3].rotate_left(16) ^ v2;
    let v0 = v0.wrapping_add(v3);
    let v3 = v3.rotate_left(21) ^ v0;
    let v2 = v2.wrapping_add(v1);
    let v1 = v1.rotate_left(17) ^ v2;
    [v0, v1, v2.rotate_left(32), v3]
}

/// `n` SipRounds.
pub fn rounds(v: [u64; 4], n: usize) -> [u64; 4] {
    let mut s = v;
    let mut i = 0;
    while i < n {
        s = sip_round(s);
        i += 1;
    }
    s
}

/// Processes one message word: v₃ ^= m, `c` SipRounds, v₀ ^= m (section 2.2, compression).
pub fn absorb_word(v: [u64; 4], m: u64, c: usize) -> [u64; 4] {
    let s = rounds([v[0], v[1], v[2], v[3] ^ m], c);
    [s[0] ^ m, s[1], s[2], s[3]]
}

/// The initial state from the 16-byte key (section 2.2, initialization); `wide` selects the
/// 16-byte output, which also flips v₁ with 0xee.
pub fn init(key: &[u8; 16], wide: bool) -> [u64; 4] {
    let k0 = load_le(key, 0, 8) as u64;
    let k1 = load_le(key, 8, 8) as u64;
    let v1 = k1 ^ 0x646f72616e646f6d;
    [
        k0 ^ 0x736f6d6570736575,
        if wide { v1 ^ 0xee } else { v1 },
        k0 ^ 0x6c7967656e657261,
        k1 ^ 0x7465646279746573,
    ]
}

/// Processes the whole message: every full 8-byte little-endian word, then the last word made of
/// the remaining bytes with the message length (mod 256) in its top byte.
pub fn absorb(v: [u64; 4], msg: &[u8], c: usize) -> [u64; 4] {
    let mut s = v;
    let mut off = 0;
    while msg.len() - off >= 8 {
        s = absorb_word(s, load_le(msg, off, 8) as u64, c);
        off += 8;
    }
    let last = (load_le(msg, off, msg.len() - off) as u64) | ((msg.len() as u64) << 56);
    absorb_word(s, last, c)
}

/// v₂ ^= `x`, then `d` SipRounds, returning the state and v₀ ⊕ v₁ ⊕ v₂ ⊕ v₃ (finalization).
pub fn finalize(v: [u64; 4], x: u64, d: usize) -> ([u64; 4], u64) {
    let s = rounds([v[0], v[1], v[2] ^ x, v[3]], d);
    (s, s[0] ^ s[1] ^ s[2] ^ s[3])
}

/// The 8 bytes of `x`, least significant first.
pub fn store_le(x: u64) -> [u8; 8] {
    let mut out = [0u8; 8];
    let mut i = 0;
    while i < 8 {
        out[i] = (x >> (8 * i)) as u8;
        i += 1;
    }
    out
}

/// SipHash-c-d with an 8-byte tag. (OpenSSL reads a round count of 0 as its default, 2 or 4.)
pub fn siphash(key: &[u8; 16], msg: &[u8], c: usize, d: usize) -> [u8; 8] {
    let v = absorb(init(key, false), msg, c);
    let (_, h) = finalize(v, 0xff, d);
    store_le(h)
}

/// SipHash-c-d with a 16-byte tag.
pub fn siphash128(key: &[u8; 16], msg: &[u8], c: usize, d: usize) -> [u8; 16] {
    let v = absorb(init(key, true), msg, c);
    let (s, h0) = finalize(v, 0xee, d);
    let (_, h1) = finalize([s[0], s[1] ^ 0xdd, s[2], s[3]], 0, d);
    let lo = store_le(h0);
    let hi = store_le(h1);
    let mut out = [0u8; 16];
    let mut i = 0;
    while i < 16 {
        out[i] = if i < 8 { lo[i] } else { hi[i - 8] };
        i += 1;
    }
    out
}
