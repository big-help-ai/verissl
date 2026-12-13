use verissl::poly1305::poly1305;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// The system's `openssl mac poly1305` as a reference.
fn openssl_poly1305(key: &[u8; 32], msg: &[u8]) -> String {
    use std::io::Write;
    let mut child = std::process::Command::new("openssl")
        .args(["mac", "-macopt", &format!("hexkey:{}", hex(key)), "-in", "/dev/stdin", "Poly1305"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("openssl");
    child.stdin.take().unwrap().write_all(msg).unwrap();
    String::from_utf8(child.wait_with_output().unwrap().stdout).unwrap().trim().to_lowercase()
}

/// RFC 8439 section 2.5.2.
#[test]
fn poly1305_rfc8439() {
    let key: [u8; 32] = unhex("85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b")
        .try_into()
        .unwrap();
    assert_eq!(hex(&poly1305(&key, b"Cryptographic Forum Research Group")), "a8061dc1305136c6c22b8baf0c0127a9");
}

/// Edge cases: lengths around the block size, and keys and messages of all 0xff bytes, which push
/// the accumulator close to p, against `openssl`.
#[test]
fn poly1305_openssl() {
    let keys: [[u8; 32]; 3] = [
        core::array::from_fn(|i| (i * 37 + 11) as u8),
        [0xff; 32],
        core::array::from_fn(|i| if i < 16 { 0xff } else { 0 }),
    ];
    for key in &keys {
        for len in [0usize, 1, 15, 16, 17, 31, 32, 33, 64, 100] {
            for fill in [0x00u8, 0xff, 0x5a] {
                let msg = vec![fill; len];
                assert_eq!(hex(&poly1305(key, &msg)), openssl_poly1305(key, &msg), "len {len} fill {fill:#x}");
            }
        }
    }
}
