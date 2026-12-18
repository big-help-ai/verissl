//! Message padding shared by MD5, SHA-1 and SHA-256 (RFC 1321 section 3.1-3.2, FIPS 180-4 section
//! 5.1.1): the message, the byte 0x80, zeros, and the message length in bits as a 64-bit integer
//! (little-endian for MD5, big-endian for SHA), filling a whole number of 64-byte blocks.

/// Copies the 64 bytes of `msg` starting at `off` into a block.
pub fn load_block(msg: &[u8], off: usize) -> [u8; 64] {
    let mut block = [0u8; 64];
    let mut i = 0;
    while i < 64 {
        block[i] = msg[off + i];
        i += 1;
    }
    block
}

/// Writes the 8 length bytes `len` into the last 8 bytes of `block`.
pub fn with_len(block: [u8; 64], len: [u8; 8]) -> [u8; 64] {
    let mut b = block;
    b[56] = len[0];
    b[57] = len[1];
    b[58] = len[2];
    b[59] = len[3];
    b[60] = len[4];
    b[61] = len[5];
    b[62] = len[6];
    b[63] = len[7];
    b
}

/// A message length of `n` bytes as a 64-bit number of bits, big-endian (SHA-1 and SHA-2).
pub fn be_bit_len(n: usize) -> [u8; 8] {
    let bits = (n as u64) * 8;
    [
        (bits >> 56) as u8,
        (bits >> 48) as u8,
        (bits >> 40) as u8,
        (bits >> 32) as u8,
        (bits >> 24) as u8,
        (bits >> 16) as u8,
        (bits >> 8) as u8,
        bits as u8,
    ]
}

/// A message length of `n` bytes as a 64-bit number of bits, little-endian (MD5).
pub fn le_bit_len(n: usize) -> [u8; 8] {
    let bits = (n as u64) * 8;
    [
        bits as u8,
        (bits >> 8) as u8,
        (bits >> 16) as u8,
        (bits >> 24) as u8,
        (bits >> 32) as u8,
        (bits >> 40) as u8,
        (bits >> 48) as u8,
        (bits >> 56) as u8,
    ]
}

/// The last one or two blocks of the padded message, for the `msg.len() - off < 64` bytes left after
/// the full blocks. The flag says whether the second block is used (when those bytes, 0x80 and the
/// length do not fit in one block). `len` is the encoded length (`be_bit_len` or `le_bit_len`).
pub fn tail(msg: &[u8], off: usize, len: [u8; 8]) -> ([u8; 64], [u8; 64], bool) {
    let rem = msg.len() - off;
    let mut block = [0u8; 64];
    let mut i = 0;
    while i < rem {
        block[i] = msg[off + i];
        i += 1;
    }
    block[rem] = 0x80;
    if rem >= 56 {
        (block, with_len([0u8; 64], len), true)
    } else {
        (with_len(block, len), [0u8; 64], false)
    }
}
