//! Message padding shared by SHA-1 and SHA-256 (FIPS 180-4, section 5.1.1): the message, the byte
//! 0x80, zeros, and the message length in bits as a 64-bit big-endian integer, filling a whole
//! number of 64-byte blocks.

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

/// Writes `bit_len` big-endian into the last 8 bytes of `block`.
pub fn with_len(block: [u8; 64], bit_len: u64) -> [u8; 64] {
    let mut b = block;
    b[56] = (bit_len >> 56) as u8;
    b[57] = (bit_len >> 48) as u8;
    b[58] = (bit_len >> 40) as u8;
    b[59] = (bit_len >> 32) as u8;
    b[60] = (bit_len >> 24) as u8;
    b[61] = (bit_len >> 16) as u8;
    b[62] = (bit_len >> 8) as u8;
    b[63] = bit_len as u8;
    b
}

/// The last one or two blocks of the padded message, for the `msg.len() - off < 64` bytes left after
/// the full blocks. The flag says whether the second block is used (when those bytes, 0x80 and the
/// length do not fit in one block).
pub fn tail(msg: &[u8], off: usize) -> ([u8; 64], [u8; 64], bool) {
    let rem = msg.len() - off;
    let mut block = [0u8; 64];
    let mut i = 0;
    while i < rem {
        block[i] = msg[off + i];
        i += 1;
    }
    block[rem] = 0x80;
    let bit_len = (msg.len() as u64) * 8;
    if rem >= 56 {
        (block, with_len([0u8; 64], bit_len), true)
    } else {
        (with_len(block, bit_len), [0u8; 64], false)
    }
}
