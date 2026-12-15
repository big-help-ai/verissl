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

#[test]
fn sha224_fips_vectors() {
    // FIPS 180-4 / NIST examples for SHA-224, and the padding boundaries (from `shasum -a 224`).
    use verissl::sha256::sha224;
    assert_eq!(hex(&sha224(b"")), "d14a028c2a3a2bc9476102bb288234c415a2b01f828ea62ac5b3e42f");
    assert_eq!(hex(&sha224(b"abc")), "23097d223405d8228642a477bda255b32aadbce4bda0b3f7e36c9da7");
    assert_eq!(
        hex(&sha224(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")),
        "75388b16512776cc5dba5da1fd890150b0c6455cb4f58b1952522525"
    );
    assert_eq!(hex(&sha224(&[b'x'; 55])), "2791c7d25712eb5be75c30b2d45f6fce96e5a50ee64cf373056704a3");
    assert_eq!(hex(&sha224(&[b'x'; 56])), "82199913c2712c46707ad08c8bfa2a69f68e9092dc5cdfaaaf07d77f");
    assert_eq!(hex(&sha224(&[b'x'; 64])), "08c3050e95fe11eacb9dc7824bf6a92bcf2d59c21701321fba0e62c5");
    let million_a = vec![b'a'; 1_000_000];
    assert_eq!(hex(&sha224(&million_a)), "20794655980c91d8bbb4c1ea97618a4bf03f42581948b2ee4ee7ad67");
}
