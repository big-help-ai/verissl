use verissl::x25519::x25519;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn b32(s: &str) -> [u8; 32] {
    let v: Vec<u8> = (0..64).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect();
    v.try_into().unwrap()
}

/// RFC 7748 section 5.2, and further cases computed with the `cryptography` Python package
/// (scalar and coordinate of all 0xff bytes, where bit 255 must be ignored and u ≥ p).
#[test]
fn x25519_vectors() {
    let cases = [
        ("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4",
         "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c",
         "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"),
        ("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d",
         "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493",
         "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957"),
        ("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
         "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
         "96186d56afdbfeda62f0d07168fa8b142b3d8530e9705fd818cfd33591ea927f"),
        ("0100000000000000000000000000000000000000000000000000000000000000",
         "0900000000000000000000000000000000000000000000000000000000000000",
         "2fe57da347cd62431528daac5fbb290730fff684afc4cfc2ed90995f58cb3b74"),
    ];
    for (k, u, out) in cases {
        assert_eq!(hex(&x25519(&b32(k), &b32(u))), out);
    }
}

/// RFC 7748 section 5.2, the iterated test after 1 and 1000 iterations.
#[test]
fn x25519_iterated() {
    let mut k = b32("0900000000000000000000000000000000000000000000000000000000000000");
    let mut u = k;
    for i in 0..1000 {
        let r = x25519(&k, &u);
        u = k;
        k = r;
        if i == 0 {
            assert_eq!(hex(&k), "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079");
        }
    }
    assert_eq!(hex(&k), "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51");
}
