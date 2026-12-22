use verissl::ripemd160::ripemd160;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn ripemd160_vectors() {
    // The paper's test vectors, the padding boundaries and 1000 "a" (from `openssl dgst -ripemd160`).
    assert_eq!(hex(&ripemd160(b"")), "9c1185a5c5e9fc54612808977ee8f548b2258d31");
    assert_eq!(hex(&ripemd160(b"abc")), "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc");
    assert_eq!(hex(&ripemd160(b"message digest")), "5d0689ef49d2fae572b881b123a85ffa21595f36");
    assert_eq!(hex(&ripemd160(&[b'x'; 55])), "c35538a4ab9792cab98479aa3ae2cc435c699b64");
    assert_eq!(hex(&ripemd160(&[b'x'; 56])), "af13b5ead9b74a9a6b97c4a612ddfd0baf61ff11");
    assert_eq!(hex(&ripemd160(&[b'x'; 64])), "bab3f04cc25d952a882718636600f5b22307ac41");
    assert_eq!(hex(&ripemd160(&[b'a'; 1000])), "aa69deee9a8922e92f8105e007f76110f381e9cf");
    assert_eq!(hex(&ripemd160(&vec![b'a'; 1_000_000])), "52783243c1697bdbe16d37f97f68f08325dc1528");
}
