//! Entry points with the names and signatures of OpenSSL (`SHA256`, `SHA224`, `SHA1`, `MD5`, `RIPEMD160`, `HMAC`, `EVP_sha256`) and
//! BoringSSL (`X25519`, `X25519_public_from_private`, `SIPHASH_24`, `CRYPTO_chacha_20`, `HKDF`,
//! `HKDF_extract`, `HKDF_expand`), so C code written against those calls can link against
//! verissl instead. Only SHA-256 is available as a digest: any other `EVP_MD` is refused.

#![allow(non_snake_case)]

use std::{cell::UnsafeCell, ffi::c_void, os::raw::c_int, os::raw::c_uint, ptr};

use crate::*;

/// Opaque digest handle; the only instance is the one `EVP_sha256` returns.
#[repr(C)]
pub struct EVP_MD {
    _private: u8,
}

static SHA256_MD: EVP_MD = EVP_MD { _private: 0 };

/// OpenSSL writes to a static buffer when the caller passes no output (not thread safe there either).
struct StaticOut(UnsafeCell<[u8; 32]>);
unsafe impl Sync for StaticOut {}
static STATIC_OUT: StaticOut = StaticOut(UnsafeCell::new([0; 32]));

fn is_sha256(md: *const EVP_MD) -> bool {
    ptr::eq(md, &SHA256_MD)
}

unsafe fn out_or_static(md: *mut u8) -> *mut u8 {
    if md.is_null() {
        STATIC_OUT.0.get() as *mut u8
    } else {
        md
    }
}

#[no_mangle]
pub extern "C" fn EVP_sha256() -> *const EVP_MD {
    &SHA256_MD
}

/// OpenSSL `SHA256`.
#[no_mangle]
pub unsafe extern "C" fn SHA256(d: *const u8, n: usize, md: *mut u8) -> *mut u8 {
    let md = out_or_static(md);
    verissl_sha256(d, n, md);
    md
}

/// OpenSSL `SHA224`.
#[no_mangle]
pub unsafe extern "C" fn SHA224(d: *const u8, n: usize, md: *mut u8) -> *mut u8 {
    let md = out_or_static(md);
    verissl_sha224(d, n, md);
    md
}

/// OpenSSL `SHA1`.
#[no_mangle]
pub unsafe extern "C" fn SHA1(d: *const u8, n: usize, md: *mut u8) -> *mut u8 {
    let md = out_or_static(md);
    verissl_sha1(d, n, md);
    md
}

/// OpenSSL `MD5`.
#[no_mangle]
pub unsafe extern "C" fn MD5(d: *const u8, n: usize, md: *mut u8) -> *mut u8 {
    let md = out_or_static(md);
    verissl_md5(d, n, md);
    md
}

/// OpenSSL `RIPEMD160`.
#[no_mangle]
pub unsafe extern "C" fn RIPEMD160(d: *const u8, n: usize, md: *mut u8) -> *mut u8 {
    let md = out_or_static(md);
    verissl_ripemd160(d, n, md);
    md
}

/// OpenSSL `HMAC`; returns NULL for any digest other than `EVP_sha256()`.
#[no_mangle]
pub unsafe extern "C" fn HMAC(
    evp_md: *const EVP_MD,
    key: *const c_void,
    key_len: c_int,
    data: *const u8,
    data_len: usize,
    md: *mut u8,
    md_len: *mut c_uint,
) -> *mut u8 {
    if !is_sha256(evp_md) || key_len < 0 {
        return ptr::null_mut();
    }
    let md = out_or_static(md);
    verissl_hmac_sha256(key as *const u8, key_len as usize, data, data_len, md);
    if !md_len.is_null() {
        *md_len = 32;
    }
    md
}

/// BoringSSL `X25519`: returns 0 when the shared key is all zeros (a small-order peer value).
#[no_mangle]
pub unsafe extern "C" fn X25519(out_shared_key: *mut u8, private_key: *const u8, peer_public_value: *const u8) -> c_int {
    verissl_x25519(out_shared_key, private_key, peer_public_value);
    let k: &[u8; 32] = array(out_shared_key);
    (k.iter().fold(0u8, |acc, b| acc | b) != 0) as c_int
}

/// BoringSSL `X25519_public_from_private`.
#[no_mangle]
pub unsafe extern "C" fn X25519_public_from_private(out_public_value: *mut u8, private_key: *const u8) {
    let mut base = [0u8; 32];
    base[0] = 9;
    verissl_x25519(out_public_value, private_key, base.as_ptr());
}

/// BoringSSL `SIPHASH_24`: the key as two words, the 8-byte tag as a word (little-endian).
#[no_mangle]
pub unsafe extern "C" fn SIPHASH_24(key: *const u64, input: *const u8, input_len: usize) -> u64 {
    let mut k = [0u8; 16];
    k[..8].copy_from_slice(&(*key).to_le_bytes());
    k[8..].copy_from_slice(&(*key.add(1)).to_le_bytes());
    let mut tag = [0u8; 8];
    verissl_siphash(k.as_ptr(), input, input_len, 2, 4, tag.as_mut_ptr());
    u64::from_le_bytes(tag)
}

/// BoringSSL `CRYPTO_chacha_20`.
#[no_mangle]
pub unsafe extern "C" fn CRYPTO_chacha_20(
    out: *mut u8,
    in_: *const u8,
    in_len: usize,
    key: *const u8,
    nonce: *const u8,
    counter: u32,
) {
    verissl_chacha20(key, nonce, counter, in_, in_len, out);
}

/// BoringSSL `HKDF`.
#[no_mangle]
pub unsafe extern "C" fn HKDF(
    out_key: *mut u8,
    out_len: usize,
    digest: *const EVP_MD,
    secret: *const u8,
    secret_len: usize,
    salt: *const u8,
    salt_len: usize,
    info: *const u8,
    info_len: usize,
) -> c_int {
    if !is_sha256(digest) {
        return 0;
    }
    let mut prk = [0u8; 32];
    verissl_hkdf_sha256_extract(salt, salt_len, secret, secret_len, prk.as_mut_ptr());
    verissl_hkdf_sha256_expand(prk.as_ptr(), 32, info, info_len, out_key, out_len)
}

/// BoringSSL `HKDF_extract`.
#[no_mangle]
pub unsafe extern "C" fn HKDF_extract(
    out_key: *mut u8,
    out_len: *mut usize,
    digest: *const EVP_MD,
    secret: *const u8,
    secret_len: usize,
    salt: *const u8,
    salt_len: usize,
) -> c_int {
    if !is_sha256(digest) {
        return 0;
    }
    verissl_hkdf_sha256_extract(salt, salt_len, secret, secret_len, out_key);
    *out_len = 32;
    1
}

/// BoringSSL `HKDF_expand`.
#[no_mangle]
pub unsafe extern "C" fn HKDF_expand(
    out_key: *mut u8,
    out_len: usize,
    digest: *const EVP_MD,
    prk: *const u8,
    prk_len: usize,
    info: *const u8,
    info_len: usize,
) -> c_int {
    if !is_sha256(digest) {
        return 0;
    }
    verissl_hkdf_sha256_expand(prk, prk_len, info, info_len, out_key, out_len)
}
