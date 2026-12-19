use verissl::sm3::sm3;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn sm3_vectors() {
    // The standard's two examples (draft-sca-cfrg-sm3 appendix A), and the empty message, the
    // padding boundaries and a million "a" (from `openssl dgst -sm3`).
    assert_eq!(hex(&sm3(b"abc")), "66c7f0f462eeedd9d1f2d46bdc10e4e24167c4875cf2f7a2297da02b8f4ba8e0");
    assert_eq!(
        hex(&sm3(&b"abcd".repeat(16))),
        "debe9ff92275b8a138604889c18e5a4d6fdb70e5387e5765293dcba39c0c5732"
    );
    assert_eq!(hex(&sm3(b"")), "1ab21d8355cfa17f8e61194831e81a8f22bec8c728fefb747ed035eb5082aa2b");
    assert_eq!(hex(&sm3(&[b'x'; 55])), "ff8f8d58b95a1f90e39d96f739fa873eee33c0a80e59c7bbbf184eb7d9b1f112");
    assert_eq!(hex(&sm3(&[b'x'; 56])), "c4c1c6206d36c325e66ae5432948b26f04acff8dfc0ea2606a79d59b83a16d61");
    assert_eq!(hex(&sm3(&[b'x'; 64])), "ad6af8cbe6a5a10beac0ecd1df9fa779228553fd7ead00313765349b32bd81ce");
    assert_eq!(hex(&sm3(&vec![b'a'; 1_000_000])), "c8aaf89429554029e231941a2acc0ad61ff2a5acd8fadd25847a3a732b3b02c3");
}
