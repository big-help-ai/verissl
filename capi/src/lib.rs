//! C API for verissl.
//!
//! Every function here only converts C pointers into Rust slices and arrays and calls the proven
//! functions of the `verissl` crate; this glue itself is not proven. Inputs with length 0 may be
//! NULL. Fixed-size arguments (keys, nonces, tags, X25519 values) must point to that many bytes.

#![allow(clippy::missing_safety_doc)]

use std::{ptr, slice};

use verissl::{aead, blake2b, blake2s, chacha20, hkdf, hmac, keccak, md5, poly1305, ripemd160, sha1, sha256, siphash, sm3, sm4, x25519};

#[cfg(feature = "compat")]
mod compat;

/// The largest HKDF-SHA256 output, 255 · 32 bytes (RFC 5869).
pub const HKDF_MAX_LEN: usize = 255 * 32;

pub(crate) unsafe fn input<'a>(p: *const u8, n: usize) -> &'a [u8] {
    if n == 0 {
        &[]
    } else {
        slice::from_raw_parts(p, n)
    }
}

pub(crate) unsafe fn array<'a, const N: usize>(p: *const u8) -> &'a [u8; N] {
    &*(p as *const [u8; N])
}

pub(crate) unsafe fn output(out: *mut u8, data: &[u8]) {
    if !data.is_empty() {
        ptr::copy_nonoverlapping(data.as_ptr(), out, data.len());
    }
}

/// SHA-256 (FIPS 180-4): writes 32 bytes to `out`.
#[no_mangle]
pub unsafe extern "C" fn verissl_sha256(msg: *const u8, msg_len: usize, out: *mut u8) {
    output(out, &sha256::sha256(input(msg, msg_len)));
}

/// SHA-224 (FIPS 180-4): writes 28 bytes to `out`.
#[no_mangle]
pub unsafe extern "C" fn verissl_sha224(msg: *const u8, msg_len: usize, out: *mut u8) {
    output(out, &sha256::sha224(input(msg, msg_len)));
}

/// SHA-1 (FIPS 180-4), for legacy uses only: writes 20 bytes to `out`.
#[no_mangle]
pub unsafe extern "C" fn verissl_sha1(msg: *const u8, msg_len: usize, out: *mut u8) {
    output(out, &sha1::sha1(input(msg, msg_len)));
}

/// MD5 (RFC 1321), for legacy uses only: writes 16 bytes to `out`.
#[no_mangle]
pub unsafe extern "C" fn verissl_md5(msg: *const u8, msg_len: usize, out: *mut u8) {
    output(out, &md5::md5(input(msg, msg_len)));
}

/// SM3 (GB/T 32905-2016): writes 32 bytes to `out`.
#[no_mangle]
pub unsafe extern "C" fn verissl_sm3(msg: *const u8, msg_len: usize, out: *mut u8) {
    output(out, &sm3::sm3(input(msg, msg_len)));
}

/// SM4-ECB (GB/T 32907-2016) without padding: encrypts `len` bytes of `data` with a 16-byte `key`
/// into `out`. Returns 1, or 0 (writing nothing) when `len` is not a multiple of 16.
#[no_mangle]
pub unsafe extern "C" fn verissl_sm4_ecb_encrypt(key: *const u8, data: *const u8, len: usize, out: *mut u8) -> i32 {
    if len % 16 != 0 {
        return 0;
    }
    output(out, &sm4::ecb_encrypt(array(key), input(data, len)));
    1
}

/// SM4-ECB decryption without padding, as `verissl_sm4_ecb_encrypt`.
#[no_mangle]
pub unsafe extern "C" fn verissl_sm4_ecb_decrypt(key: *const u8, data: *const u8, len: usize, out: *mut u8) -> i32 {
    if len % 16 != 0 {
        return 0;
    }
    output(out, &sm4::ecb_decrypt(array(key), input(data, len)));
    1
}

/// BLAKE2s (RFC 7693): writes `out_len` bytes (1 to 32) of the hash of `msg` with an optional
/// `key` (at most 32 bytes), an 8-byte `salt` and an 8-byte `personal` (NULL for zeros). Returns 1,
/// or 0 (writing nothing) for a bad key or output length.
#[no_mangle]
pub unsafe extern "C" fn verissl_blake2s(
    key: *const u8,
    key_len: usize,
    salt: *const u8,
    personal: *const u8,
    msg: *const u8,
    msg_len: usize,
    out: *mut u8,
    out_len: usize,
) -> i32 {
    if key_len > 32 || out_len == 0 || out_len > 32 {
        return 0;
    }
    let zeros = [0u8; 8];
    let salt = if salt.is_null() { &zeros } else { array(salt) };
    let personal = if personal.is_null() { &zeros } else { array(personal) };
    output(out, &blake2s::blake2s(input(key, key_len), salt, personal, out_len, input(msg, msg_len)));
    1
}

/// BLAKE2b (RFC 7693): writes `out_len` bytes (1 to 64) of the hash of `msg` with an optional
/// `key` (at most 64 bytes), a 16-byte `salt` and a 16-byte `personal` (NULL for zeros). Returns 1,
/// or 0 (writing nothing) for a bad key or output length.
#[no_mangle]
pub unsafe extern "C" fn verissl_blake2b(
    key: *const u8,
    key_len: usize,
    salt: *const u8,
    personal: *const u8,
    msg: *const u8,
    msg_len: usize,
    out: *mut u8,
    out_len: usize,
) -> i32 {
    if key_len > 64 || out_len == 0 || out_len > 64 {
        return 0;
    }
    let zeros = [0u8; 16];
    let salt = if salt.is_null() { &zeros } else { array(salt) };
    let personal = if personal.is_null() { &zeros } else { array(personal) };
    output(out, &blake2b::blake2b(input(key, key_len), salt, personal, out_len, input(msg, msg_len)));
    1
}

/// The Keccak sponge (FIPS 202) with `rate` bytes (a multiple of 8, at most 200) and domain byte
/// `ds`: writes `out_len` bytes. Returns 1, or 0 (writing nothing) for a bad rate.
#[no_mangle]
pub unsafe extern "C" fn verissl_keccak(rate: usize, ds: u8, msg: *const u8, msg_len: usize, out: *mut u8, out_len: usize) -> i32 {
    if rate == 0 || rate > 200 || rate % 8 != 0 {
        return 0;
    }
    output(out, &keccak::keccak(rate, ds, input(msg, msg_len), out_len));
    1
}

/// SHA3-224, SHA3-256, SHA3-384 and SHA3-512 (FIPS 202).
#[no_mangle]
pub unsafe extern "C" fn verissl_sha3_224(msg: *const u8, msg_len: usize, out: *mut u8) {
    verissl_keccak(144, 0x06, msg, msg_len, out, 28);
}
#[no_mangle]
pub unsafe extern "C" fn verissl_sha3_256(msg: *const u8, msg_len: usize, out: *mut u8) {
    verissl_keccak(136, 0x06, msg, msg_len, out, 32);
}
#[no_mangle]
pub unsafe extern "C" fn verissl_sha3_384(msg: *const u8, msg_len: usize, out: *mut u8) {
    verissl_keccak(104, 0x06, msg, msg_len, out, 48);
}
#[no_mangle]
pub unsafe extern "C" fn verissl_sha3_512(msg: *const u8, msg_len: usize, out: *mut u8) {
    verissl_keccak(72, 0x06, msg, msg_len, out, 64);
}

/// SHAKE128 and SHAKE256 (FIPS 202): `out_len` bytes of output.
#[no_mangle]
pub unsafe extern "C" fn verissl_shake128(msg: *const u8, msg_len: usize, out: *mut u8, out_len: usize) {
    verissl_keccak(168, 0x1f, msg, msg_len, out, out_len);
}
#[no_mangle]
pub unsafe extern "C" fn verissl_shake256(msg: *const u8, msg_len: usize, out: *mut u8, out_len: usize) {
    verissl_keccak(136, 0x1f, msg, msg_len, out, out_len);
}

/// RIPEMD-160: writes 20 bytes to `out`.
#[no_mangle]
pub unsafe extern "C" fn verissl_ripemd160(msg: *const u8, msg_len: usize, out: *mut u8) {
    output(out, &ripemd160::ripemd160(input(msg, msg_len)));
}

/// HMAC-SHA256 (FIPS 198-1): writes 32 bytes to `out`.
#[no_mangle]
pub unsafe extern "C" fn verissl_hmac_sha256(
    key: *const u8,
    key_len: usize,
    msg: *const u8,
    msg_len: usize,
    out: *mut u8,
) {
    output(out, &hmac::hmac_sha256(input(key, key_len), input(msg, msg_len)));
}

/// HKDF-SHA256 extract (RFC 5869): writes the 32-byte PRK to `out`.
#[no_mangle]
pub unsafe extern "C" fn verissl_hkdf_sha256_extract(
    salt: *const u8,
    salt_len: usize,
    ikm: *const u8,
    ikm_len: usize,
    out: *mut u8,
) {
    output(out, &hkdf::extract(input(salt, salt_len), input(ikm, ikm_len)));
}

/// HKDF-SHA256 expand (RFC 5869): writes `out_len` bytes. Returns 1, or 0 (writing nothing) when
/// `out_len` is over 8160.
#[no_mangle]
pub unsafe extern "C" fn verissl_hkdf_sha256_expand(
    prk: *const u8,
    prk_len: usize,
    info: *const u8,
    info_len: usize,
    out: *mut u8,
    out_len: usize,
) -> i32 {
    if out_len > HKDF_MAX_LEN {
        return 0;
    }
    output(out, &hkdf::expand(input(prk, prk_len), input(info, info_len), out_len));
    1
}

/// ChaCha20 (RFC 8439): XORs `len` bytes of key stream, starting at block `counter`, into `out`.
/// `out` may equal `in`.
#[no_mangle]
pub unsafe extern "C" fn verissl_chacha20(
    key: *const u8,
    nonce: *const u8,
    counter: u32,
    in_: *const u8,
    len: usize,
    out: *mut u8,
) {
    let ct = chacha20::encrypt(array(key), counter, array(nonce), input(in_, len));
    output(out, &ct);
}

/// Poly1305 (RFC 8439): writes the 16-byte tag of `msg` under the one-time `key` (32 bytes).
#[no_mangle]
pub unsafe extern "C" fn verissl_poly1305(key: *const u8, msg: *const u8, msg_len: usize, out: *mut u8) {
    output(out, &poly1305::poly1305(array(key), input(msg, msg_len)));
}

/// ChaCha20-Poly1305 encryption (RFC 8439): writes `pt_len` bytes of ciphertext to `ct` and the
/// 16-byte tag to `tag`.
#[no_mangle]
pub unsafe extern "C" fn verissl_chacha20_poly1305_seal(
    key: *const u8,
    nonce: *const u8,
    aad: *const u8,
    aad_len: usize,
    pt: *const u8,
    pt_len: usize,
    ct: *mut u8,
    tag: *mut u8,
) {
    let (c, t) = aead::seal(array(key), array(nonce), input(aad, aad_len), input(pt, pt_len));
    output(ct, &c);
    output(tag, &t);
}

/// ChaCha20-Poly1305 decryption (RFC 8439): returns 1 and writes `ct_len` bytes of plaintext to
/// `pt`, or returns 0 and writes nothing when the tag does not match.
#[no_mangle]
pub unsafe extern "C" fn verissl_chacha20_poly1305_open(
    key: *const u8,
    nonce: *const u8,
    aad: *const u8,
    aad_len: usize,
    ct: *const u8,
    ct_len: usize,
    tag: *const u8,
    pt: *mut u8,
) -> i32 {
    match aead::open(array(key), array(nonce), input(aad, aad_len), input(ct, ct_len), array(tag)) {
        Some(p) => {
            output(pt, &p);
            1
        }
        None => 0,
    }
}

/// SipHash-c-d (8-byte tag) of `msg` under the 16-byte `key`; SipHash-2-4 is `c = 2`, `d = 4`.
#[no_mangle]
pub unsafe extern "C" fn verissl_siphash(key: *const u8, msg: *const u8, msg_len: usize, c: usize, d: usize, out: *mut u8) {
    output(out, &siphash::siphash(array(key), input(msg, msg_len), c, d));
}

/// SipHash-c-d with a 16-byte tag.
#[no_mangle]
pub unsafe extern "C" fn verissl_siphash128(key: *const u8, msg: *const u8, msg_len: usize, c: usize, d: usize, out: *mut u8) {
    output(out, &siphash::siphash128(array(key), input(msg, msg_len), c, d));
}

/// X25519 (RFC 7748): writes the 32-byte result of `scalar` times the point `u` to `out`.
#[no_mangle]
pub unsafe extern "C" fn verissl_x25519(out: *mut u8, scalar: *const u8, u: *const u8) {
    output(out, &x25519::x25519(array(scalar), array(u)));
}
