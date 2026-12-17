use verissl::siphash::{siphash, siphash128};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

const KEY: [u8; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15];

#[test]
fn siphash_reference_vectors() {
    // The authors' reference vectors (vectors.h): key 00..0f, message 00..(n-1).
    let msg: Vec<u8> = (0..64).collect();
    assert_eq!(hex(&siphash(&KEY, &msg[..0], 2, 4)), "310e0edd47db6f72");
    assert_eq!(hex(&siphash(&KEY, &msg[..15], 2, 4)), "e545be4961ca29a1"); // the paper's example
    assert_eq!(hex(&siphash128(&KEY, &msg[..0], 2, 4)), "a3817f04ba25a8e66df67214c7550293");
    assert_eq!(hex(&siphash128(&KEY, &msg[..15], 2, 4)), "5493e99933b0a8117e08ec0f97cfc3d9");
}

fn openssl_siphash(msg: &[u8], size: usize, c: usize, d: usize) -> String {
    let key: String = hex(&KEY);
    let out = std::process::Command::new("openssl")
        .args([
            "mac", "-macopt", &format!("hexkey:{key}"), "-macopt", &format!("size:{size}"),
            "-macopt", &format!("c-rounds:{c}"), "-macopt", &format!("d-rounds:{d}"),
            "-in", "/dev/stdin", "SIPHASH",
        ])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .and_then(|mut child| {
            use std::io::Write;
            child.stdin.take().unwrap().write_all(msg)?;
            child.wait_with_output()
        })
        .expect("openssl");
    String::from_utf8(out.stdout).unwrap().trim().to_lowercase()
}

/// Every message length around the word boundaries, several round counts and both tag sizes,
/// against the system's openssl.
#[test]
fn siphash_against_openssl() {
    let msg: Vec<u8> = (0..40u8).map(|i| i.wrapping_mul(37).wrapping_add(5)).collect();
    for (c, d) in [(2, 4), (1, 3), (4, 8), (1, 1)] {
        for len in [0usize, 1, 7, 8, 9, 15, 16, 17, 39] {
            assert_eq!(hex(&siphash(&KEY, &msg[..len], c, d)), openssl_siphash(&msg[..len], 8, c, d), "c={c} d={d} len={len}");
            assert_eq!(hex(&siphash128(&KEY, &msg[..len], c, d)), openssl_siphash(&msg[..len], 16, c, d), "c={c} d={d} len={len}");
        }
    }
}
