use verissl::chacha20::{block, encrypt, quarter_round};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn key_0_to_31() -> [u8; 32] {
    core::array::from_fn(|i| i as u8)
}

/// RFC 8439 section 2.1.1.
#[test]
fn quarter_round_rfc8439() {
    assert_eq!(
        quarter_round(0x11111111, 0x01020304, 0x9b8d6f43, 0x01234567),
        (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb)
    );
}

/// RFC 8439 section 2.3.2.
#[test]
fn block_rfc8439() {
    let nonce = [0, 0, 0, 0x09, 0, 0, 0, 0x4a, 0, 0, 0, 0];
    assert_eq!(
        hex(&block(&key_0_to_31(), 1, &nonce)),
        "10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e\
         d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e"
    );
}

/// The system's `openssl enc -chacha20`, whose 16-byte IV is the 32-bit counter (little-endian)
/// followed by the nonce.
fn openssl_chacha20(key: &[u8; 32], counter: u32, nonce: &[u8; 12], msg: &[u8]) -> String {
    use std::io::Write;
    let mut iv = counter.to_le_bytes().to_vec();
    iv.extend_from_slice(nonce);
    let mut child = std::process::Command::new("openssl")
        .args(["enc", "-chacha20", "-K", &hex(key), "-iv", &hex(&iv)])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("openssl");
    child.stdin.take().unwrap().write_all(msg).unwrap();
    hex(&child.wait_with_output().unwrap().stdout)
}

/// RFC 8439 section 2.4.2, the "sunscreen" message, and lengths around block boundaries against
/// `openssl`.
#[test]
fn encrypt_rfc8439_and_openssl() {
    let nonce = [0, 0, 0, 0, 0, 0, 0, 0x4a, 0, 0, 0, 0];
    let msg = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    assert_eq!(
        hex(&encrypt(&key_0_to_31(), 1, &nonce, msg)),
        "6e2e359a2568f98041ba0728dd0d6981e97e7aec1d4360c20a27afccfd9fae0b\
         f91b65c5524733ab8f593dabcd62b3571639d624e65152ab8f530c359f0861d8\
         07ca0dbf500d6a6156a38e088a22b65e52bc514d16ccf806818ce91ab7793736\
         5af90bbf74a35be6b40b8eedf2785e42874d"
    );
    for len in [0usize, 1, 63, 64, 65, 128, 200] {
        let msg: Vec<u8> = (0..len).map(|i| (i * 7) as u8).collect();
        let ours = hex(&encrypt(&key_0_to_31(), 7, &nonce, &msg));
        assert_eq!(ours, openssl_chacha20(&key_0_to_31(), 7, &nonce, &msg), "length {len}");
        assert_eq!(encrypt(&key_0_to_31(), 7, &nonce, &encrypt(&key_0_to_31(), 7, &nonce, &msg)), msg);
    }
}
