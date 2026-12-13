//! X25519 (RFC 7748, section 5).
//!
//! Field elements modulo p = 2²⁵⁵ − 19 are five 51-bit limbs in `u64`s; limb products are taken
//! in `u128`, and 2²⁵⁵ is folded back in as 19.

use crate::poly1305::load_le;

/// 2⁵¹ − 1.
const M51: u64 = 0x7ffffffffffff;

/// The limbs of a field element, least significant first.
pub type Fe = [u64; 5];

/// decodeUCoordinate: the 32 bytes as a little-endian number with bit 255 ignored, as limbs.
pub fn fe_decode(b: &[u8; 32]) -> Fe {
    let lo = load_le(b, 0, 16);
    let hi = load_le(b, 16, 16);
    [
        (lo & 0x7ffffffffffff) as u64,
        ((lo >> 51) & 0x7ffffffffffff) as u64,
        (((lo >> 102) + (hi << 26)) & 0x7ffffffffffff) as u64,
        ((hi >> 25) & 0x7ffffffffffff) as u64,
        ((hi >> 76) & 0x7ffffffffffff) as u64,
    ]
}

/// Limb-wise sum.
pub fn fe_add(a: Fe, b: Fe) -> Fe {
    [a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4]]
}

/// a − b + 2p, limb-wise: congruent to a − b and never negative for limbs below 2⁵².
pub fn fe_sub(a: Fe, b: Fe) -> Fe {
    [
        a[0] + 0xfffffffffffda - b[0],
        a[1] + 0xffffffffffffe - b[1],
        a[2] + 0xffffffffffffe - b[2],
        a[3] + 0xffffffffffffe - b[3],
        a[4] + 0xffffffffffffe - b[4],
    ]
}

/// a₀·b₀ + a₁·b₁ + a₂·b₂ + a₃·b₃ + a₄·b₄ in 128 bits.
pub fn dot5(a: Fe, b0: u64, b1: u64, b2: u64, b3: u64, b4: u64) -> u128 {
    (a[0] as u128) * (b0 as u128)
        + (a[1] as u128) * (b1 as u128)
        + (a[2] as u128) * (b2 as u128)
        + (a[3] as u128) * (b3 as u128)
        + (a[4] as u128) * (b4 as u128)
}

/// Carries d₀ … d₄ into 51-bit limbs, folding the carry out of d₄ (a multiple of 2²⁵⁵) back into
/// limb 0 as 19 times as much.
pub fn carry(d0: u128, d1: u128, d2: u128, d3: u128, d4: u128) -> Fe {
    let d1 = d1 + (d0 >> 51);
    let d2 = d2 + (d1 >> 51);
    let d3 = d3 + (d2 >> 51);
    let d4 = d4 + (d3 >> 51);
    let h0 = (d0 & 0x7ffffffffffff) + (d4 >> 51) * 19;
    let h1 = (d1 & 0x7ffffffffffff) + (h0 >> 51);
    [
        (h0 & 0x7ffffffffffff) as u64,
        h1 as u64,
        (d2 & 0x7ffffffffffff) as u64,
        (d3 & 0x7ffffffffffff) as u64,
        (d4 & 0x7ffffffffffff) as u64,
    ]
}

/// a · b modulo p, partially reduced (limbs below 2⁵²). Requires limbs below 2⁵⁴.
pub fn fe_mul(a: Fe, b: Fe) -> Fe {
    let s1 = b[1] * 19;
    let s2 = b[2] * 19;
    let s3 = b[3] * 19;
    let s4 = b[4] * 19;
    carry(
        dot5(a, b[0], s4, s3, s2, s1),
        dot5(a, b[1], b[0], s4, s3, s2),
        dot5(a, b[2], b[1], b[0], s4, s3),
        dot5(a, b[3], b[2], b[1], b[0], s4),
        dot5(a, b[4], b[3], b[2], b[1], b[0]),
    )
}

/// Swaps a and b when `swap` is 1 and leaves them when it is 0, without branching on it.
pub fn fe_cswap(swap: u64, a: Fe, b: Fe) -> (Fe, Fe) {
    let mask = 0u64.wrapping_sub(swap);
    let t0 = mask & (a[0] ^ b[0]);
    let t1 = mask & (a[1] ^ b[1]);
    let t2 = mask & (a[2] ^ b[2]);
    let t3 = mask & (a[3] ^ b[3]);
    let t4 = mask & (a[4] ^ b[4]);
    (
        [a[0] ^ t0, a[1] ^ t1, a[2] ^ t2, a[3] ^ t3, a[4] ^ t4],
        [b[0] ^ t0, b[1] ^ t1, b[2] ^ t2, b[3] ^ t3, b[4] ^ t4],
    )
}

/// The bits of p − 2 = 2²⁵⁵ − 21, little-endian bytes.
const P_MINUS_2: [u8; 32] = [
    0xeb, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
];

/// z^(p−2), which is z⁻¹ for nonzero z, by square-and-multiply over the public exponent.
pub fn fe_invert(z: Fe) -> Fe {
    let mut r: Fe = [1, 0, 0, 0, 0];
    let mut i: usize = 255;
    while i > 0 {
        i -= 1;
        r = fe_mul(r, r);
        if (P_MINUS_2[i / 8] >> (i % 8)) & 1 == 1 {
            r = fe_mul(r, z);
        }
    }
    r
}

/// carry pass for limbs below 2⁵⁴: limbs 0, 2, 3, 4 below 2⁵¹, limb 1 at most 2⁵¹.
pub fn carry_full(h: Fe) -> Fe {
    let h1 = h[1] + (h[0] >> 51);
    let h2 = h[2] + (h1 >> 51);
    let h3 = h[3] + (h2 >> 51);
    let h4 = h[4] + (h3 >> 51);
    let h0 = (h[0] & M51) + (h4 >> 51) * 19;
    [h0 & M51, (h1 & M51) + (h0 >> 51), h2 & M51, h3 & M51, h4 & M51]
}

/// ⌊(h + 19) / 2²⁵⁵⌋ for carried limbs: 1 exactly when h ≥ p (given h < 2p).
pub fn reduce_q(h: Fe) -> u64 {
    let q = (h[0] + 19) >> 51;
    let q = (h[1] + q) >> 51;
    let q = (h[2] + q) >> 51;
    let q = (h[3] + q) >> 51;
    (h[4] + q) >> 51
}

/// h + 19q with carries and bit 255 dropped, which is h − pq; every limb ends below 2⁵¹.
pub fn sub_pq(h: Fe, q: u64) -> Fe {
    let h0 = h[0] + 19 * q;
    let h1 = h[1] + (h0 >> 51);
    let h2 = h[2] + (h1 >> 51);
    let h3 = h[3] + (h2 >> 51);
    let h4 = h[4] + (h3 >> 51);
    [h0 & M51, h1 & M51, h2 & M51, h3 & M51, h4 & M51]
}

/// h modulo p with every limb below 2⁵¹. Requires limbs below 2⁵⁴. After one carry pass h < 2p,
/// and carrying h + 19 through to bit 255 gives q = 1 exactly when h ≥ p; adding 19q and dropping
/// bit 255 then subtracts pq. Nothing branches on h.
pub fn fe_reduce(h: Fe) -> Fe {
    let h = carry_full(h);
    sub_pq(h, reduce_q(h))
}

/// encodeUCoordinate: the element modulo p as 32 little-endian bytes.
pub fn fe_encode(h: Fe) -> [u8; 32] {
    let h = fe_reduce(h);
    let lo = (h[0] as u128)
        .wrapping_add((h[1] as u128) << 51)
        .wrapping_add((h[2] as u128) << 102);
    let hi = ((h[2] >> 26) as u128)
        .wrapping_add((h[3] as u128) << 25)
        .wrapping_add((h[4] as u128) << 76);
    let mut out = [0u8; 32];
    let mut i = 0;
    while i < 16 {
        out[i] = (lo >> (8 * i)) as u8;
        out[16 + i] = (hi >> (8 * i)) as u8;
        i += 1;
    }
    out
}

/// decodeScalar25519: clear the low three bits and the top bit, set bit 254.
pub fn clamp(k: &[u8; 32]) -> [u8; 32] {
    let mut c = *k;
    c[0] &= 248;
    c[31] &= 127;
    c[31] |= 64;
    c
}

/// One ladder step on (x₂, z₂, x₃, z₃) with x₁ the input coordinate (section 5).
pub fn ladder_step(x1: Fe, x2: Fe, z2: Fe, x3: Fe, z3: Fe) -> (Fe, Fe, Fe, Fe) {
    let a = fe_add(x2, z2);
    let aa = fe_mul(a, a);
    let b = fe_sub(x2, z2);
    let bb = fe_mul(b, b);
    let e = fe_sub(aa, bb);
    let c = fe_add(x3, z3);
    let d = fe_sub(x3, z3);
    let da = fe_mul(d, a);
    let cb = fe_mul(c, b);
    let s = fe_add(da, cb);
    let x3 = fe_mul(s, s);
    let t = fe_sub(da, cb);
    let z3 = fe_mul(x1, fe_mul(t, t));
    let x2 = fe_mul(aa, bb);
    let z2 = fe_mul(e, fe_add(aa, fe_mul([121665, 0, 0, 0, 0], e)));
    (x2, z2, x3, z3)
}

/// X25519(k, u): the Montgomery ladder over the clamped scalar's bits 254 … 0.
pub fn x25519(k: &[u8; 32], u: &[u8; 32]) -> [u8; 32] {
    let k = clamp(k);
    let x1 = fe_decode(u);
    let mut x2: Fe = [1, 0, 0, 0, 0];
    let mut z2: Fe = [0, 0, 0, 0, 0];
    let mut x3 = x1;
    let mut z3: Fe = [1, 0, 0, 0, 0];
    let mut swap: u64 = 0;
    let mut t: usize = 255;
    while t > 0 {
        t -= 1;
        let kt = ((k[t / 8] >> (t % 8)) & 1) as u64;
        swap ^= kt;
        let (a, b) = fe_cswap(swap, x2, x3);
        let (c, d) = fe_cswap(swap, z2, z3);
        swap = kt;
        let (nx2, nz2, nx3, nz3) = ladder_step(x1, a, c, b, d);
        x2 = nx2;
        z2 = nz2;
        x3 = nx3;
        z3 = nz3;
    }
    let (x2, _) = fe_cswap(swap, x2, x3);
    let (z2, _) = fe_cswap(swap, z2, z3);
    fe_encode(fe_mul(x2, fe_invert(z2)))
}
