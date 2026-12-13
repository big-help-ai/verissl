use verissl::aead::{open, seal};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

/// RFC 8439 section 2.8.2.
#[test]
fn aead_rfc8439() {
    let key: [u8; 32] = unhex("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f").try_into().unwrap();
    let nonce: [u8; 12] = unhex("070000004041424344454647").try_into().unwrap();
    let aad = unhex("50515253c0c1c2c3c4c5c6c7");
    let pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let (ct, tag) = seal(&key, &nonce, &aad, pt);
    assert_eq!(
        hex(&ct),
        "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6\
         3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36\
         92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc\
         3ff4def08e4b7a9de576d26586cec64b6116"
    );
    assert_eq!(hex(&tag), "1ae10b594f09e26a7e902ecbd0600691");
    assert_eq!(open(&key, &nonce, &aad, &ct, &tag).as_deref(), Some(&pt[..]));
}

/// Round trips over lengths around the 16-byte padding, and rejection of any changed byte.
#[test]
fn aead_round_trip_and_forgery() {
    let key: [u8; 32] = core::array::from_fn(|i| (i * 7 + 1) as u8);
    let nonce: [u8; 12] = core::array::from_fn(|i| i as u8);
    for alen in [0usize, 1, 15, 16, 17] {
        for plen in [0usize, 1, 15, 16, 17, 64, 65] {
            let aad: Vec<u8> = (0..alen).map(|i| i as u8).collect();
            let pt: Vec<u8> = (0..plen).map(|i| (i * 3) as u8).collect();
            let (ct, tag) = seal(&key, &nonce, &aad, &pt);
            assert_eq!(open(&key, &nonce, &aad, &ct, &tag), Some(pt.clone()));
            let mut bad_tag = tag;
            bad_tag[15] ^= 1;
            assert_eq!(open(&key, &nonce, &aad, &ct, &bad_tag), None);
            if plen > 0 {
                let mut bad_ct = ct.clone();
                bad_ct[0] ^= 0x80;
                assert_eq!(open(&key, &nonce, &aad, &bad_ct, &tag), None);
            }
        }
    }
}
