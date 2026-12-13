//! The ChaCha20-Poly1305 AEAD (RFC 8439, section 2.8).

use crate::bytes::append;
use crate::chacha20::{block, encrypt};
use crate::poly1305::poly1305;
use alloc::vec::Vec;

/// The one-time Poly1305 key: the first 32 bytes of ChaCha20 block 0 (section 2.6).
pub fn poly1305_key_gen(key: &[u8; 32], nonce: &[u8; 12]) -> [u8; 32] {
    let b = block(key, 0, nonce);
    let mut otk = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        otk[i] = b[i];
        i += 1;
    }
    otk
}

/// Zero bytes up to the next multiple of 16 (`pad16`).
pub fn pad16(mut v: Vec<u8>) -> Vec<u8> {
    let n = (16 - v.len() % 16) % 16;
    let mut i = 0;
    while i < n {
        v.push(0);
        i += 1;
    }
    v
}

/// The eight little-endian bytes of `x` (`num_to_8_le_bytes`).
pub fn push_le64(mut v: Vec<u8>, x: u64) -> Vec<u8> {
    let mut i: usize = 0;
    while i < 8 {
        v.push((x >> (8 * i)) as u8);
        i += 1;
    }
    v
}

/// The Poly1305 input: aad ‖ pad16(aad) ‖ ciphertext ‖ pad16(ciphertext) ‖ len(aad) ‖ len(ciphertext).
pub fn mac_data(aad: &[u8], ct: &[u8]) -> Vec<u8> {
    let v = pad16(append(Vec::new(), aad));
    let v = pad16(append(v, ct));
    let v = push_le64(v, aad.len() as u64);
    push_le64(v, ct.len() as u64)
}

/// Tags are compared without branching on their contents.
pub fn tags_equal(a: &[u8; 16], b: &[u8; 16]) -> bool {
    let mut d = 0u8;
    let mut i = 0;
    while i < 16 {
        d |= a[i] ^ b[i];
        i += 1;
    }
    d == 0
}

/// AEAD encryption (section 2.8): the ciphertext, and the tag over the additional data and it.
pub fn seal(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], pt: &[u8]) -> (Vec<u8>, [u8; 16]) {
    let otk = poly1305_key_gen(key, nonce);
    let ct = encrypt(key, 1, nonce, pt);
    let tag = poly1305(&otk, &mac_data(aad, &ct));
    (ct, tag)
}

/// AEAD decryption: the plaintext if the tag matches, nothing otherwise.
pub fn open(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], ct: &[u8], tag: &[u8; 16]) -> Option<Vec<u8>> {
    let otk = poly1305_key_gen(key, nonce);
    let expected = poly1305(&otk, &mac_data(aad, ct));
    if tags_equal(&expected, tag) {
        Some(encrypt(key, 1, nonce, ct))
    } else {
        None
    }
}
