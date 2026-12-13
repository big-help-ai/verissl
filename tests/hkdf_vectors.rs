use verissl::hkdf::{expand, extract};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// The system's `openssl kdf` as a reference.
fn openssl_hkdf(ikm: &[u8], salt: &[u8], info: &[u8], len: usize) -> String {
    let mut args = vec![
        "kdf".to_string(), "-keylen".into(), len.to_string(),
        "-kdfopt".into(), "digest:SHA256".into(),
        "-kdfopt".into(), format!("hexkey:{}", hex(ikm)),
        "-kdfopt".into(), format!("hexinfo:{}", hex(info)),
    ];
    if !salt.is_empty() {
        args.extend(["-kdfopt".into(), format!("hexsalt:{}", hex(salt))]);
    }
    args.push("HKDF".into());
    let out = std::process::Command::new("openssl").args(&args).output().expect("openssl");
    String::from_utf8(out.stdout).unwrap().trim().replace(':', "").to_lowercase()
}

/// RFC 5869 appendix A, test cases 1–3 (the SHA-256 ones).
#[test]
fn hkdf_sha256_rfc5869() {
    let cases = [
        (vec![0x0b; 22], unhex("000102030405060708090a0b0c"), unhex("f0f1f2f3f4f5f6f7f8f9"), 42,
         "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5",
         "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"),
        ((0x00u8..=0x4f).collect(), (0x60u8..=0xaf).collect(), (0xb0u8..=0xff).collect(), 82,
         "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244",
         "b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71cc30c58179ec3e87c14c01d5c1f3434f1d87"),
        (vec![0x0b; 22], vec![], vec![], 42,
         "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04",
         "8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8"),
    ];
    for (ikm, salt, info, len, prk, okm) in cases {
        let p = extract(&salt, &ikm);
        assert_eq!(hex(&p), prk);
        assert_eq!(hex(&expand(&p, &info, len)), okm);
        assert_eq!(openssl_hkdf(&ikm, &salt, &info, len), okm);
    }
}

/// Output lengths around block boundaries, and the maximum, against `openssl`.
#[test]
fn hkdf_sha256_lengths() {
    let ikm = b"input key material";
    let salt = b"salt";
    for len in [0usize, 1, 31, 32, 33, 64, 65, 255 * 32] {
        let ours = hex(&expand(&extract(salt, ikm), b"info", len));
        if len > 0 {
            assert_eq!(ours, openssl_hkdf(ikm, salt, b"info", len), "length {len}");
        } else {
            assert_eq!(ours, "");
        }
    }
}

#[test]
#[should_panic]
fn hkdf_sha256_too_long() {
    expand(&[0; 32], b"", 255 * 32 + 1);
}
