//! Byte-vector helpers shared by the algorithms.

use alloc::vec::Vec;

/// `v` followed by the first `n` bytes of `s`.
pub fn append_prefix(mut v: Vec<u8>, s: &[u8], n: usize) -> Vec<u8> {
    let mut j = 0;
    while j < n {
        v.push(s[j]);
        j += 1;
    }
    v
}

/// `v` followed by all of `s`.
pub fn append(v: Vec<u8>, s: &[u8]) -> Vec<u8> {
    append_prefix(v, s, s.len())
}
