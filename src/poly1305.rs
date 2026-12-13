//! Poly1305 (RFC 8439, section 2.5).
//!
//! The accumulator is kept in five 26-bit limbs (the "donna" representation), so that a limb
//! product fits in 64 bits and the reduction modulo p = 2¹³⁰ − 5 folds 2¹³⁰ into 5.

/// 2²⁶ − 1.
const M26: u64 = 0x3ffffff;

/// The `len` bytes of `b` from `off`, as a little-endian number (`len` ≤ 16).
pub fn load_le(b: &[u8], off: usize, len: usize) -> u128 {
    let mut x: u128 = 0;
    let mut i = 0;
    while i < len {
        x = x + ((b[off + i] as u128) << (8 * i));
        i += 1;
    }
    x
}

/// The five 26-bit limbs of a 128-bit number, least significant first.
pub fn limbs(x: u128) -> [u64; 5] {
    [
        (x & 0x3ffffff) as u64,
        ((x >> 26) & 0x3ffffff) as u64,
        ((x >> 52) & 0x3ffffff) as u64,
        ((x >> 78) & 0x3ffffff) as u64,
        (x >> 104) as u64,
    ]
}

/// Limb-wise sum.
pub fn add(h: [u64; 5], m: [u64; 5]) -> [u64; 5] {
    [h[0] + m[0], h[1] + m[1], h[2] + m[2], h[3] + m[3], h[4] + m[4]]
}

/// a₀·b₀ + a₁·b₁ + a₂·b₂ + a₃·b₃ + a₄·b₄.
pub fn dot5(a: [u64; 5], b0: u64, b1: u64, b2: u64, b3: u64, b4: u64) -> u64 {
    a[0] * b0 + a[1] * b1 + a[2] * b2 + a[3] * b3 + a[4] * b4
}

/// Carries d₀ … d₄ into 26-bit limbs, folding the carry out of d₄ (a multiple of 2¹³⁰) back
/// into limb 0 as 5 times as much.
pub fn carry(d0: u64, d1: u64, d2: u64, d3: u64, d4: u64) -> [u64; 5] {
    let d1 = d1 + (d0 >> 26);
    let d2 = d2 + (d1 >> 26);
    let d3 = d3 + (d2 >> 26);
    let d4 = d4 + (d3 >> 26);
    let h0 = (d0 & M26) + (d4 >> 26) * 5;
    let h1 = (d1 & M26) + (h0 >> 26);
    [h0 & M26, h1, d2 & M26, d3 & M26, d4 & M26]
}

/// h · r modulo p, partially reduced: the result is congruent to h · r and its limbs are below
/// 2²⁷. Requires h's limbs below 2²⁸ and r's below 2²⁶.
pub fn mul(h: [u64; 5], r: [u64; 5]) -> [u64; 5] {
    let s1 = r[1] * 5;
    let s2 = r[2] * 5;
    let s3 = r[3] * 5;
    let s4 = r[4] * 5;
    carry(
        dot5(h, r[0], s4, s3, s2, s1),
        dot5(h, r[1], r[0], s4, s3, s2),
        dot5(h, r[2], r[1], r[0], s4, s3),
        dot5(h, r[3], r[2], r[1], r[0], s4),
        dot5(h, r[4], r[3], r[2], r[1], r[0]),
    )
}

/// One carry pass over limbs below 2²⁷: afterwards limbs 0, 2, 3 and 4 are below 2²⁶ and limb 1 is
/// at most 2²⁶, and the value is unchanged modulo p.
pub fn carry_full(h: [u64; 5]) -> [u64; 5] {
    let h1 = h[1] + (h[0] >> 26);
    let h2 = h[2] + (h1 >> 26);
    let h3 = h[3] + (h2 >> 26);
    let h4 = h[4] + (h3 >> 26);
    let h0 = (h[0] & M26) + (h4 >> 26) * 5;
    [h0 & M26, (h1 & M26) + (h0 >> 26), h2 & M26, h3 & M26, h4 & M26]
}

/// h + 5 with carries; limb 4 is left uncarried, so it is at least 2²⁶ exactly when h + 5 ≥ 2¹³⁰.
pub fn add5(h: [u64; 5]) -> [u64; 5] {
    let g0 = h[0] + 5;
    let g1 = h[1] + (g0 >> 26);
    let g2 = h[2] + (g1 >> 26);
    let g3 = h[3] + (g2 >> 26);
    let g4 = h[4] + (g3 >> 26);
    [g0 & M26, g1 & M26, g2 & M26, g3 & M26, g4]
}

/// Each limb from `a` where `mask` is zero and from `b` where it is all ones.
pub fn select(a: [u64; 5], b: [u64; 5], mask: u64) -> [u64; 5] {
    [
        (a[0] & !mask) | (b[0] & mask),
        (a[1] & !mask) | (b[1] & mask),
        (a[2] & !mask) | (b[2] & mask),
        (a[3] & !mask) | (b[3] & mask),
        (a[4] & !mask) | (b[4] & mask),
    ]
}

/// h modulo p, fully reduced. Requires h's limbs below 2²⁷. The choice between h and h − p is
/// made with a mask, not a branch: g = h + 5 − 2¹³⁰ is h − p, and is used when h + 5 ≥ 2¹³⁰.
pub fn finalize(h: [u64; 5]) -> [u64; 5] {
    let h = carry_full(h);
    let g = add5(h);
    let mask = 0u64.wrapping_sub(g[4] >> 26);
    select(h, [g[0], g[1], g[2], g[3], g[4] & M26], mask)
}

/// (h + s) mod 2¹²⁸ as 16 little-endian bytes.
pub fn tag(h: [u64; 5], s: u128) -> [u8; 16] {
    let acc = (h[0] as u128)
        .wrapping_add((h[1] as u128) << 26)
        .wrapping_add((h[2] as u128) << 52)
        .wrapping_add((h[3] as u128) << 78)
        .wrapping_add((h[4] as u128) << 104);
    let t = acc.wrapping_add(s);
    let mut out = [0u8; 16];
    let mut i = 0;
    while i < 16 {
        out[i] = (t >> (8 * i)) as u8;
        i += 1;
    }
    out
}

/// The message block at `off` with the byte 0x01 appended, as limbs: 2¹²⁸ is added to a full
/// block, and 2^(8·len) to a shorter final one.
pub fn block_limbs(msg: &[u8], off: usize, len: usize) -> [u64; 5] {
    let n = load_le(msg, off, len);
    if len == 16 {
        let m = limbs(n);
        [m[0], m[1], m[2], m[3], m[4] + (1 << 24)]
    } else {
        limbs(n + (1 << (8 * len)))
    }
}

/// The Poly1305 one-time authenticator (section 2.5.1): r is the clamped first half of the key,
/// s the second half.
pub fn poly1305(key: &[u8; 32], msg: &[u8]) -> [u8; 16] {
    let r = limbs(load_le(key, 0, 16) & 0x0ffffffc0ffffffc0ffffffc0fffffff);
    let s = load_le(key, 16, 16);
    let mut h = [0u64; 5];
    let mut off = 0;
    while off < msg.len() {
        let len = if msg.len() - off < 16 { msg.len() - off } else { 16 };
        h = mul(add(h, block_limbs(msg, off, len)), r);
        off += len;
    }
    tag(finalize(h), s)
}
