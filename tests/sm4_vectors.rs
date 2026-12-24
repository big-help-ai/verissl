use verissl::sm4::{decrypt_block, ecb_decrypt, ecb_encrypt, encrypt_block};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn arr16(v: &[u8]) -> [u8; 16] {
    v.try_into().unwrap()
}

#[test]
fn sm4_standard_vectors() {
    // GB/T 32907-2016 appendix A: example 1, and example 2 (one million encryptions).
    let key = arr16(&unhex("0123456789abcdeffedcba9876543210"));
    let ct = encrypt_block(&key, &key);
    assert_eq!(hex(&ct), "681edf34d206965e86b3e94f536e4246");
    assert_eq!(decrypt_block(&key, &ct), key);
    let mut b = key;
    for _ in 0..1_000_000 {
        b = encrypt_block(&key, &b);
    }
    assert_eq!(hex(&b), "595298c7c6fd271f0402f804c33d3f66");
}

#[test]
fn sm4_ecb_matches_openssl() {
    // Pseudo-random keys and messages of 0 to 5 blocks, against `openssl enc -sm4-ecb -nopad`.
    let mut seed: u32 = 0x5eed;
    let mut next = || {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        (seed >> 24) as u8
    };
    for blocks in 0..6 {
        let key: Vec<u8> = (0..16).map(|_| next()).collect();
        let msg: Vec<u8> = (0..16 * blocks).map(|_| next()).collect();
        for decrypt in [false, true] {
            let mut args = vec!["enc", "-sm4-ecb", "-nopad", "-K"];
            let k = hex(&key);
            args.push(&k);
            if decrypt {
                args.push("-d");
            }
            let out = std::process::Command::new("openssl")
                .args(&args)
                .stdin(std::process::Stdio::piped())
                .stdout(std::process::Stdio::piped())
                .spawn()
                .and_then(|mut child| {
                    use std::io::Write;
                    child.stdin.take().unwrap().write_all(&msg)?;
                    child.wait_with_output()
                })
                .expect("openssl");
            let ours = if decrypt { ecb_decrypt(&arr16(&key), &msg) } else { ecb_encrypt(&arr16(&key), &msg) };
            assert_eq!(hex(&ours), hex(&out.stdout), "blocks {blocks} decrypt {decrypt}");
        }
    }
    // A partial tail block is ignored.
    let key = [7u8; 16];
    let msg = [1u8; 37];
    assert_eq!(ecb_encrypt(&key, &msg), ecb_encrypt(&key, &msg[..32]));
    assert_eq!(ecb_decrypt(&key, &ecb_encrypt(&key, &msg)), msg[..32].to_vec());
}
