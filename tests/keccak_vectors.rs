use verissl::keccak::keccak;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn msg() -> Vec<u8> {
    (0..400u32).map(|i| ((i * 37 + 5) % 256) as u8).collect()
}

#[test]
fn sha3_fips202() {
    // FIPS 202 / NIST examples for the empty message, and lengths around the rate (Python hashlib).
    let m = msg();
    let cases: [(usize, usize, usize, &str); 8] = [
        (144, 28, 0, "6b4e03423667dbb73b6e15454f0eb1abd4597f9a1b078e3f5b5a6bc7"),
        (144, 28, 137, "84eac8e0389e23e1c5ff3c14d0b91d56fa59e8f38768f7115b4646d5"),
        (136, 32, 0, "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"),
        (136, 32, 135, "e3d204d8d06f51f16bffdfaf5328bf7feb7a30ae241bd9b9d9411a54636f415c"),
        (136, 32, 136, "8280d8a11820614071ba8b980f6ccea9d554ed0bc4bc7730cbf3db255d4634e8"),
        (136, 32, 400, "920daab512e469ac4877d47b789a04ffd0d63ebf486e91fc8e1068b3d8b41f0f"),
        (104, 48, 136, "8cf64ea72a0822fc2e3ee94fd3ca04fea9f783739bb6302fd12facee0e38a2769e45b0c85a3906227a2b3632e8c9f78c"),
        (72, 64, 400, "95ef2ac38442443fabdcabe15ca5a9103a8b236a45a741353a1c5c95956ea08ebeed75a9a6e4be4b59c9b48a7d259220710c54cf3e95041c53d31f5282e52b13"),
    ];
    for (rate, n, len, want) in cases {
        assert_eq!(hex(&keccak(rate, 0x06, &m[..len], n)), want, "rate={rate} len={len}");
    }
}

#[test]
fn shake_fips202() {
    let m = msg();
    assert_eq!(hex(&keccak(168, 0x1f, b"", 32)), "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26");
    assert_eq!(hex(&keccak(168, 0x1f, &m[..168], 1)), "89");
    assert_eq!(
        hex(&keccak(136, 0x1f, b"", 64)),
        "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be"
    );
    assert_eq!(hex(&keccak(136, 0x1f, &m, 17)), "f6cc8c60de10cb31063067864a60575c3e");
    // Output longer than one and two rates.
    let long = hex(&keccak(168, 0x1f, &m, 300));
    assert!(long.starts_with("2f837f10aa9edacadc6bb2ebd897c7117f7b67d61c58d43b402c3f3b6b16e619"));
    assert!(long.ends_with("2bee2d42852f079acd410582ee71a0583afb69006c"));
}

fn openssl_dgst(alg: &str, msg: &[u8], xoflen: Option<usize>) -> String {
    let mut args = vec!["dgst".to_string(), format!("-{alg}"), "-r".into()];
    if let Some(n) = xoflen {
        args.extend(["-xoflen".into(), n.to_string()]);
    }
    let out = std::process::Command::new("openssl")
        .args(&args)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .and_then(|mut child| {
            use std::io::Write;
            child.stdin.take().unwrap().write_all(msg)?;
            child.wait_with_output()
        })
        .expect("openssl");
    String::from_utf8(out.stdout).unwrap().split_whitespace().next().unwrap().to_string()
}

/// The original Keccak (domain 0x01) and OpenSSL's KECCAK-KMAC digests (domain 0x04), against
/// the system's openssl.
#[test]
fn keccak_and_kmac_against_openssl() {
    let m = msg();
    for len in [0usize, 71, 72, 135, 136, 168, 400] {
        for (alg, rate, n) in [("keccak-224", 144, 28), ("keccak-256", 136, 32), ("keccak-384", 104, 48), ("keccak-512", 72, 64)] {
            assert_eq!(hex(&keccak(rate, 0x01, &m[..len], n)), openssl_dgst(alg, &m[..len], None), "{alg} len={len}");
        }
        for (alg, rate) in [("keccak-kmac-128", 168), ("keccak-kmac-256", 136)] {
            for n in [1usize, 32, 200] {
                assert_eq!(hex(&keccak(rate, 0x04, &m[..len], n)), openssl_dgst(alg, &m[..len], Some(n)), "{alg} len={len} n={n}");
            }
        }
    }
}
