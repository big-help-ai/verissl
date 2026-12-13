use verissl::hmac::hmac_sha256;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// RFC 4231 test cases 1–4, 6 and 7 (case 5 checks a truncated output, which this API does not offer).
#[test]
fn hmac_sha256_rfc4231() {
    let cases: [(Vec<u8>, Vec<u8>, &str); 6] = [
        (vec![0x0b; 20], b"Hi There".to_vec(),
         "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"),
        (b"Jefe".to_vec(), b"what do ya want for nothing?".to_vec(),
         "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"),
        (vec![0xaa; 20], vec![0xdd; 50],
         "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"),
        ((1u8..=25).collect(), vec![0xcd; 50],
         "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"),
        (vec![0xaa; 131], b"Test Using Larger Than Block-Size Key - Hash Key First".to_vec(),
         "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"),
        (vec![0xaa; 131],
         b"This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm.".to_vec(),
         "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2"),
    ];
    for (key, msg, want) in cases {
        assert_eq!(hex(&hmac_sha256(&key, &msg)), want);
    }
}

/// Keys of exactly B, B - 1 and B + 1 bytes, against the system's openssl.
#[test]
fn hmac_sha256_key_length_boundaries() {
    for klen in [0usize, 63, 64, 65] {
        let key = vec![0x6b; klen];
        let ours = hex(&hmac_sha256(&key, b"msg"));
        let hexkey = hex(&key);
        let out = std::process::Command::new("openssl")
            .args(["mac", "-digest", "SHA256", "-macopt", &format!("hexkey:{hexkey}"), "-in", "/dev/stdin", "HMAC"])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .and_then(|mut c| {
                use std::io::Write;
                c.stdin.take().unwrap().write_all(b"msg")?;
                c.wait_with_output()
            })
            .expect("openssl");
        let theirs = String::from_utf8(out.stdout).unwrap().trim().to_lowercase();
        assert_eq!(ours, theirs, "key length {klen}");
    }
}
