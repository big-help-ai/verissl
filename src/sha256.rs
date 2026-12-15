//! SHA-256 and SHA-224 (FIPS 180-4, sections 6.2 and 6.3).

/// The round constants K₀ … K₆₃ (FIPS 180-4, section 4.2.2).
pub const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// The initial hash value H⁽⁰⁾ (FIPS 180-4, section 5.3.3).
pub const H0: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

/// The SHA-224 initial hash value H⁽⁰⁾ (FIPS 180-4, section 5.3.2).
pub const H0_224: [u32; 8] = [
    0xc1059ed8, 0x367cd507, 0x3070dd17, 0xf70e5939, 0xffc00b31, 0x68581511, 0x64f98fa7, 0xbefa4fa4,
];

pub fn ch(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (!x & z)
}

pub fn maj(x: u32, y: u32, z: u32) -> u32 {
    (x & y) ^ (x & z) ^ (y & z)
}

pub fn big_sigma0(x: u32) -> u32 {
    x.rotate_right(2) ^ x.rotate_right(13) ^ x.rotate_right(22)
}

pub fn big_sigma1(x: u32) -> u32 {
    x.rotate_right(6) ^ x.rotate_right(11) ^ x.rotate_right(25)
}

pub fn small_sigma0(x: u32) -> u32 {
    x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3)
}

pub fn small_sigma1(x: u32) -> u32 {
    x.rotate_right(17) ^ x.rotate_right(19) ^ (x >> 10)
}

/// Reads the big-endian word at byte offset `4 * i` of a block.
pub fn be_word(block: &[u8; 64], i: usize) -> u32 {
    ((block[4 * i] as u32) << 24)
        | ((block[4 * i + 1] as u32) << 16)
        | ((block[4 * i + 2] as u32) << 8)
        | (block[4 * i + 3] as u32)
}

/// The message schedule W₀ … W₆₃ (FIPS 180-4, section 6.2.2, step 1).
pub fn schedule(block: &[u8; 64]) -> [u32; 64] {
    let mut w = [0u32; 64];
    let mut i = 0;
    while i < 16 {
        w[i] = be_word(block, i);
        i += 1;
    }
    while i < 64 {
        w[i] = small_sigma1(w[i - 2])
            .wrapping_add(w[i - 7])
            .wrapping_add(small_sigma0(w[i - 15]))
            .wrapping_add(w[i - 16]);
        i += 1;
    }
    w
}

/// One round of the compression function on the working variables a … h
/// (FIPS 180-4, section 6.2.2, step 3).
pub fn round(s: [u32; 8], k: u32, w: u32) -> [u32; 8] {
    let t1 = s[7]
        .wrapping_add(big_sigma1(s[4]))
        .wrapping_add(ch(s[4], s[5], s[6]))
        .wrapping_add(k)
        .wrapping_add(w);
    let t2 = big_sigma0(s[0]).wrapping_add(maj(s[0], s[1], s[2]));
    [t1.wrapping_add(t2), s[0], s[1], s[2], s[3].wrapping_add(t1), s[4], s[5], s[6]]
}

/// Processes one 64-byte block into the hash state (FIPS 180-4, section 6.2.2).
pub fn compress(state: [u32; 8], block: &[u8; 64]) -> [u32; 8] {
    let w = schedule(block);
    let mut s = state;
    let mut i = 0;
    while i < 64 {
        s = round(s, K[i], w[i]);
        i += 1;
    }
    let mut out = state;
    let mut j = 0;
    while j < 8 {
        out[j] = state[j].wrapping_add(s[j]);
        j += 1;
    }
    out
}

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

/// Compresses every full 64-byte block of `msg`, starting from `iv`, and returns the state and the
/// number of bytes used.
pub fn absorb(iv: [u32; 8], msg: &[u8]) -> ([u32; 8], usize) {
    let mut state = iv;
    let mut off = 0;
    while msg.len() - off >= 64 {
        let block = load_block(msg, off);
        state = compress(state, &block);
        off += 64;
    }
    (state, off)
}

/// Writes the 8 state words as 32 big-endian bytes.
pub fn digest_bytes(state: [u32; 8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut i = 0;
    while i < 8 {
        let x = state[i];
        out[4 * i] = (x >> 24) as u8;
        out[4 * i + 1] = (x >> 16) as u8;
        out[4 * i + 2] = (x >> 8) as u8;
        out[4 * i + 3] = x as u8;
        i += 1;
    }
    out
}

/// The final hash state of a message whose length in bits fits in 64 bits, starting from `iv`
/// (FIPS 180-4, sections 5.1.1 and 6.2): every block of the padded message compressed in turn.
pub fn finish(iv: [u32; 8], msg: &[u8]) -> [u32; 8] {
    let (mut state, off) = absorb(iv, msg);
    let rem = msg.len() - off;
    let mut block = [0u8; 64];
    let mut i = 0;
    while i < rem {
        block[i] = msg[off + i];
        i += 1;
    }
    block[rem] = 0x80;
    if rem >= 56 {
        state = compress(state, &block);
        block = [0u8; 64];
    }
    let bit_len = (msg.len() as u64) * 8;
    block[56] = (bit_len >> 56) as u8;
    block[57] = (bit_len >> 48) as u8;
    block[58] = (bit_len >> 40) as u8;
    block[59] = (bit_len >> 32) as u8;
    block[60] = (bit_len >> 24) as u8;
    block[61] = (bit_len >> 16) as u8;
    block[62] = (bit_len >> 8) as u8;
    block[63] = bit_len as u8;
    compress(state, &block)
}

/// SHA-256 of a message whose length in bits fits in 64 bits (FIPS 180-4, section 6.2).
pub fn sha256(msg: &[u8]) -> [u8; 32] {
    digest_bytes(finish(H0, msg))
}

/// SHA-224 of a message whose length in bits fits in 64 bits (FIPS 180-4, section 6.3): SHA-256's
/// computation from a different initial value, keeping the first 28 bytes.
pub fn sha224(msg: &[u8]) -> [u8; 28] {
    let full = digest_bytes(finish(H0_224, msg));
    let mut out = [0u8; 28];
    let mut i = 0;
    while i < 28 {
        out[i] = full[i];
        i += 1;
    }
    out
}
