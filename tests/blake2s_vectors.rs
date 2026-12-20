use verissl::blake2s::blake2s;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn arr8(s: &str) -> [u8; 8] {
    let mut a = [0u8; 8];
    let v = unhex(s);
    a[..v.len()].copy_from_slice(&v);
    a
}

#[test]
fn blake2s_rfc7693() {
    // RFC 7693 appendix B.
    assert_eq!(
        hex(&blake2s(b"", &[0; 8], &[0; 8], 32, b"abc")),
        "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982"
    );
}

#[test]
fn blake2s_parameters() {
    // Keys, salts, personalizations, output lengths and message lengths around the block size,
    // with references from Python's hashlib.blake2s.
    let msg: Vec<u8> = (0..200u32).map(|i| ((i * 37 + 5) % 256) as u8).collect();
    let k32: String = (0..32u8).map(|b| format!("{b:02x}")).collect();
    let cases: [(&str, &str, &str, usize, usize, &str); 10] = [
        ("", "", "", 32, 0, "69217a3079908094e11121d042354a7c1f55b6482ca1a51e1b250dfd1ed0eef9"),
        ("", "", "", 16, 3, "14d15ad420ffd20f681fb22097a2a955"),
        ("", "", "", 1, 64, "89"),
        ("", "", "", 32, 65, "2584439fcdf52e8b1f71b35fea5382f5fc61252ee214a1ca8c1b20b768efac10"),
        (&k32, "", "", 32, 0, "48a8997da407876b3d79c0d92325ad3b89cbb754d86ab71aee047ad345fd2c49"),
        (&k32, "", "", 32, 64, "f1ce04980dffadf1ea7a2a97e6b9ca18619db3476065cc45c149e4856d7fa433"),
        ("00", "", "", 20, 129, "05d560e10a65db51fd842a136065dceb3dd71ab8"),
        ("000102030405060708090a0b0c0d0e0f10", "0102030405060708", "090a0b0c0d0e0f10", 32, 63,
         "1f7049f7739fb353c7f6d7a252133d050920c0de499a10906d98351cb1cc0ff1"),
        ("", "0001020304050607", "706572736f6e6101", 24, 10, "5637be9534a9af7ff4a4f722ffa788812582fa43d427c4a2"),
        (&k32, "", "", 32, 200, "69c21c6f4223f5f25495389d12584d8d0d5338e9ea078e1d9c05d24de89d2e34"),
    ];
    for (key, salt, pers, nn, len, want) in cases {
        let got = blake2s(&unhex(key), &arr8(salt), &arr8(pers), nn, &msg[..len]);
        assert_eq!(hex(&got), want, "key={key} salt={salt} pers={pers} nn={nn} len={len}");
    }
}

/// BLAKE2SMAC against the system's openssl, with key, salt, custom (personalization) and size.
#[test]
fn blake2s_mac_against_openssl() {
    let msg: Vec<u8> = (0..150u8).collect();
    for (key, salt, custom, size, len) in [
        ("0001", "0102030405060708", "a1a2a3", 20usize, 3usize),
        ("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f", "", "", 32, 0),
        ("ff", "", "0011223344556677", 7, 64),
        ("0102030405", "aa", "", 32, 150),
    ] {
        let mut args = vec!["mac".to_string(), "-macopt".into(), format!("hexkey:{key}")];
        if !salt.is_empty() {
            args.extend(["-macopt".into(), format!("hexsalt:{salt}")]);
        }
        if !custom.is_empty() {
            args.extend(["-macopt".into(), format!("hexcustom:{custom}")]);
        }
        args.extend(["-macopt".into(), format!("size:{size}"), "-in".into(), "/dev/stdin".into(), "BLAKE2SMAC".into()]);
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
        let ours = hex(&blake2s(&unhex(key), &arr8(salt), &arr8(custom), size, &msg[..len]));
        assert_eq!(ours, theirs, "key={key} salt={salt} custom={custom} size={size} len={len}");
    }
}
