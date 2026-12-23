use verissl::blake2b::blake2b;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn arr16(s: &str) -> [u8; 16] {
    let mut a = [0u8; 16];
    let v = unhex(s);
    a[..v.len()].copy_from_slice(&v);
    a
}

#[test]
fn blake2b_rfc7693() {
    // RFC 7693 appendix A.
    assert_eq!(
        hex(&blake2b(b"", &[0; 16], &[0; 16], 64, b"abc")),
        "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923"
    );
}

#[test]
fn blake2b_parameters() {
    // Keys, salts, personalizations, output lengths and message lengths around the block size,
    // with references from Python's hashlib.blake2b.
    let msg: Vec<u8> = (0..300u32).map(|i| ((i * 37 + 5) % 256) as u8).collect();
    let cases: [(&str, &str, &str, usize, usize, &str); 10] = [
        ("", "", "", 64, 0, "786a02f742015903c6c6fd852552d272912f4740e15847618a86e217f71f5419d25e1031afee585313896444934eb04b903a685b1448b755d56f701afe9be2ce"),
        ("", "", "", 32, 3, "ff9e68616eef0e6ea5c6539bc50dcc0608945391522ed9e44224b0be2186bd4c"),
        ("", "", "", 1, 128, "cd"),
        ("", "", "", 64, 129, "9380091edc94d0d006450d3f070b355f7baf917fa289d5dc21d43e06e2692385e44cea1e627841b1c6d085a98156c52f3286bf4d04474ae6b4650b36c7824954"),
        ("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f", "", "", 64, 0, "10ebb67700b1868efb4417987acf4690ae9d972fb7a590c2f02871799aaa4786b5e996e8f0f4eb981fc214b005f42d2ff4233499391653df7aefcbc13fc51568"),
        ("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f", "", "", 64, 128, "2b09c139ddefcd7f917d7e32772cea97bed9d909c35330b758e5f38eae7522db77ce5922bfd96dacca598f05df2ca8b1be964f89697ef5be887da279f0a5339d"),
        ("00", "", "", 20, 257, "c85ae7ea685433aa679cb5517cb402dd8575b813"),
        ("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20", "0102030405060708090a0b0c0d0e0f10", "1112131415161718191a1b1c1d1e1f20", 64, 127, "b226e5127f72e1c90c13099cb6e1c0a9ce7f1deaeca58eb2e54f1e8c4d4832f8165508cef76c6c3534f255f9ff3eeee5e84a669a01e54d94603a009774d4cfe4"),
        ("", "000102030405060708090a0b0c0d0e0f", "706572736f6e616c697a6174696f6e21", 48, 10, "528b7b88d3d0ab22f737cd1a34a44491f1d9468a5ced4ba36160f1fe7b408037a6077d6a39593f71d9121bf57c748c3b"),
        ("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f", "", "", 64, 300, "2e3dd58d71bbfab8f686c00fca0b6e67cbf2a6e9b3f0c30f9e0319c79600df4ce34f336131b99b8e0db81d99b788000e9885f0f04021f7d1e347075030b1d007"),
    ];
    for (key, salt, pers, nn, len, want) in cases {
        let got = blake2b(&unhex(key), &arr16(salt), &arr16(pers), nn, &msg[..len]);
        assert_eq!(hex(&got), want, "key={key} salt={salt} pers={pers} nn={nn} len={len}");
    }
}

/// BLAKE2BMAC against the system's openssl, with key, salt, custom (personalization) and size.
#[test]
fn blake2b_mac_against_openssl() {
    let msg: Vec<u8> = (0..150u8).collect();
    for (key, salt, custom, size, len) in [
        ("0001", "0102030405060708090a0b0c0d0e0f10", "a1a2a3", 20usize, 3usize),
        ("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f", "", "", 64, 0),
        ("ff", "", "00112233445566778899aabbccddeeff", 7, 128),
        ("0102030405", "aa", "", 64, 150),
    ] {
        let mut args = vec!["mac".to_string(), "-macopt".into(), format!("hexkey:{key}")];
        if !salt.is_empty() {
            args.extend(["-macopt".into(), format!("hexsalt:{salt}")]);
        }
        if !custom.is_empty() {
            args.extend(["-macopt".into(), format!("hexcustom:{custom}")]);
        }
        args.extend(["-macopt".into(), format!("size:{size}"), "-in".into(), "/dev/stdin".into(), "BLAKE2BMAC".into()]);
        let out = std::process::Command::new("openssl")
            .args(&args)
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .and_then(|mut child| {
                use std::io::Write;
                child.stdin.take().unwrap().write_all(&msg[..len])?;
                child.wait_with_output()
            })
            .expect("openssl");
        let theirs = String::from_utf8(out.stdout).unwrap().trim().to_lowercase();
        let ours = hex(&blake2b(&unhex(key), &arr16(salt), &arr16(custom), size, &msg[..len]));
        assert_eq!(ours, theirs, "key={key} salt={salt} custom={custom} size={size} len={len}");
    }
}
