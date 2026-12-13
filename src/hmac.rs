//! HMAC-SHA256 (RFC 2104, FIPS 198-1).

use crate::sha256::sha256;
use alloc::vec::Vec;

/// The block size B of SHA-256 in bytes.
const B: usize = 64;

/// K₀: the key hashed down to 32 bytes if it is longer than B, then padded with zeros to B bytes
/// (FIPS 198-1, section 4, steps 1–3).
pub fn key_block(key: &[u8]) -> [u8; 64] {
    let mut k0 = [0u8; B];
    if key.len() > B {
        let d = sha256(key);
        let mut i = 0;
        while i < 32 {
            k0[i] = d[i];
            i += 1;
        }
    } else {
        let mut i = 0;
        while i < key.len() {
            k0[i] = key[i];
            i += 1;
        }
    }
    k0
}

/// (K₀ ⊕ pad) ‖ msg, where `pad` is the byte repeated in ipad or opad.
pub fn padded_concat(k0: &[u8; 64], pad: u8, msg: &[u8]) -> Vec<u8> {
    let mut v = Vec::new();
    let mut i = 0;
    while i < B {
        v.push(k0[i] ^ pad);
        i += 1;
    }
    let mut j = 0;
    while j < msg.len() {
        v.push(msg[j]);
        j += 1;
    }
    v
}

/// HMAC-SHA256(key, msg) = H((K₀ ⊕ opad) ‖ H((K₀ ⊕ ipad) ‖ msg)).
pub fn hmac_sha256(key: &[u8], msg: &[u8]) -> [u8; 32] {
    let k0 = key_block(key);
    let inner_in = padded_concat(&k0, 0x36, msg);
    let inner = sha256(&inner_in);
    let outer_in = padded_concat(&k0, 0x5c, &inner);
    sha256(&outer_in)
}
