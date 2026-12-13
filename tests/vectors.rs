use verissl::sha256::sha256;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn sha256_fips_vectors() {
    // FIPS 180-4 examples and NIST CAVP short-message vectors.
    assert_eq!(hex(&sha256(b"")), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    assert_eq!(hex(&sha256(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    assert_eq!(
        hex(&sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    let million_a = vec![b'a'; 1_000_000];
    assert_eq!(hex(&sha256(&million_a)), "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0");
}

#[test]
fn sha256_every_padding_boundary() {
    // Lengths around the 55/56/64-byte padding boundaries, checked against the system's shasum.
    for len in [55usize, 56, 57, 63, 64, 65, 119, 120, 128] {
        let msg = vec![b'x'; len];
        let ours = hex(&sha256(&msg));
        let out = std::process::Command::new("shasum")
            .args(["-a", "256"])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .and_then(|mut child| {
                use std::io::Write;
                child.stdin.take().unwrap().write_all(&msg)?;
                child.wait_with_output()
            })
            .expect("shasum");
        let theirs = String::from_utf8(out.stdout).unwrap();
        assert_eq!(ours, theirs.split_whitespace().next().unwrap(), "length {len}");
    }
}
