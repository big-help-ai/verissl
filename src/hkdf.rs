//! HKDF with SHA-256 (RFC 5869).

use crate::bytes::{append, append_prefix};
use crate::hmac::hmac_sha256;
use alloc::vec::Vec;

/// The longest output HKDF-Expand allows: 255 blocks of 32 bytes (255 · 32 = 8160).
pub const MAX_LEN: usize = 8160;

/// HKDF-Extract(salt, IKM) = HMAC-Hash(salt, IKM) (RFC 5869, section 2.2). An absent salt is the
/// empty slice, which HMAC treats the same as 32 zero bytes.
pub fn extract(salt: &[u8], ikm: &[u8]) -> [u8; 32] {
    hmac_sha256(salt, ikm)
}

/// T(1) ‖ … ‖ T(n), where T(0) is empty and T(i) = HMAC-Hash(PRK, T(i-1) ‖ info ‖ i).
pub fn expand_blocks(prk: &[u8], info: &[u8], n: usize) -> Vec<u8> {
    let mut okm = Vec::new();
    let mut t: Vec<u8> = Vec::new();
    let mut i = 1;
    while i <= n {
        let mut input = append(t, info);
        input.push(i as u8);
        let block = hmac_sha256(prk, &input);
        t = append(Vec::new(), &block);
        okm = append(okm, &block);
        i += 1;
    }
    okm
}

/// HKDF-Expand(PRK, info, L): the first L bytes of T(1) ‖ T(2) ‖ … (RFC 5869, section 2.3).
/// Panics if L is above 255 · 32.
pub fn expand(prk: &[u8], info: &[u8], len: usize) -> Vec<u8> {
    assert!(len <= MAX_LEN);
    let all = expand_blocks(prk, info, (len + 31) / 32);
    append_prefix(Vec::new(), &all, len)
}
