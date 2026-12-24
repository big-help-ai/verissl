//! Cryptographic primitives written so that Charon and Aeneas can translate them to Lean,
//! where each one is proven equal to a specification taken from its standard.
//!
//! The code style is deliberate: `while` loops, fixed-size arrays, wrapping arithmetic and no
//! iterators or traits beyond what the Aeneas standard-library models cover.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod aead;
pub mod blake2b;
pub mod blake2s;
pub mod bytes;
pub mod chacha20;
pub mod hkdf;
pub mod hmac;
pub mod keccak;
pub mod md;
pub mod md5;
pub mod poly1305;
pub mod ripemd160;
pub mod sha1;
pub mod sha256;
pub mod siphash;
pub mod sm3;
pub mod sm4;
pub mod x25519;
