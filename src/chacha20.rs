//! ChaCha20 (RFC 8439, section 2).

use alloc::vec::Vec;

/// The quarter round on four words (section 2.1).
pub fn quarter_round(a: u32, b: u32, c: u32, d: u32) -> (u32, u32, u32, u32) {
    let a = a.wrapping_add(b);
    let d = (d ^ a).rotate_left(16);
    let c = c.wrapping_add(d);
    let b = (b ^ c).rotate_left(12);
    let a = a.wrapping_add(b);
    let d = (d ^ a).rotate_left(8);
    let c = c.wrapping_add(d);
    let b = (b ^ c).rotate_left(7);
    (a, b, c, d)
}

/// QUARTERROUND(x, y, z, w) on the state (section 2.2).
pub fn qr(mut s: [u32; 16], x: usize, y: usize, z: usize, w: usize) -> [u32; 16] {
    let (a, b, c, d) = quarter_round(s[x], s[y], s[z], s[w]);
    s[x] = a;
    s[y] = b;
    s[z] = c;
    s[w] = d;
    s
}

/// Two rounds: four column rounds, then four diagonal rounds (section 2.3.1, `inner_block`).
pub fn inner_block(s: [u32; 16]) -> [u32; 16] {
    let s = qr(s, 0, 4, 8, 12);
    let s = qr(s, 1, 5, 9, 13);
    let s = qr(s, 2, 6, 10, 14);
    let s = qr(s, 3, 7, 11, 15);
    let s = qr(s, 0, 5, 10, 15);
    let s = qr(s, 1, 6, 11, 12);
    let s = qr(s, 2, 7, 8, 13);
    qr(s, 3, 4, 9, 14)
}

/// The little-endian word at bytes 4i … 4i+3.
pub fn le_word(b: &[u8], i: usize) -> u32 {
    ((b[4 * i + 3] as u32) << 24)
        | ((b[4 * i + 2] as u32) << 16)
        | ((b[4 * i + 1] as u32) << 8)
        | (b[4 * i] as u32)
}

/// The initial state: constants, key, block counter, nonce (section 2.3).
pub fn init_state(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u32; 16] {
    [
        0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
        le_word(key, 0), le_word(key, 1), le_word(key, 2), le_word(key, 3),
        le_word(key, 4), le_word(key, 5), le_word(key, 6), le_word(key, 7),
        counter, le_word(nonce, 0), le_word(nonce, 1), le_word(nonce, 2),
    ]
}

/// The ChaCha20 block function (section 2.3): 20 rounds, add the initial state, serialize
/// little-endian.
pub fn block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
    let init = init_state(key, counter, nonce);
    let mut s = init;
    let mut i: usize = 0;
    while i < 10 {
        s = inner_block(s);
        i += 1;
    }
    let mut out = [0u8; 64];
    let mut j = 0;
    while j < 16 {
        let x = s[j].wrapping_add(init[j]);
        out[4 * j] = x as u8;
        out[4 * j + 1] = (x >> 8) as u8;
        out[4 * j + 2] = (x >> 16) as u8;
        out[4 * j + 3] = (x >> 24) as u8;
        j += 1;
    }
    out
}

/// ChaCha20 encryption (section 2.4): the message XOR the key stream of blocks counter,
/// counter + 1, … (the block counter wraps modulo 2³²). Decryption is the same function.
pub fn encrypt(key: &[u8; 32], counter: u32, nonce: &[u8; 12], msg: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut ks = [0u8; 64];
    let mut i = 0;
    while i < msg.len() {
        if i % 64 == 0 {
            ks = block(key, counter.wrapping_add((i / 64) as u32), nonce);
        }
        out.push(msg[i] ^ ks[i % 64]);
        i += 1;
    }
    out
}
