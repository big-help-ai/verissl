use verissl::md5::md5;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

#[test]
fn md5_rfc1321_vectors() {
    // RFC 1321 appendix A.5, the padding boundaries and a million "a" (from the system's md5).
    assert_eq!(hex(&md5(b"")), "d41d8cd98f00b204e9800998ecf8427e");
    assert_eq!(hex(&md5(b"a")), "0cc175b9c0f1b6a831c399e269772661");
    assert_eq!(hex(&md5(b"abc")), "900150983cd24fb0d6963f7d28e17f72");
    assert_eq!(hex(&md5(b"message digest")), "f96b697d7cb7938d525a2f31aaf161d0");
    assert_eq!(hex(&md5(b"abcdefghijklmnopqrstuvwxyz")), "c3fcd3d76192e4007dfb496cca67e13b");
    assert_eq!(
        hex(&md5(b"12345678901234567890123456789012345678901234567890123456789012345678901234567890")),
        "57edf4a22be3c955ac49da2e2107b67a"
    );
    assert_eq!(hex(&md5(&[b'x'; 55])), "04364420e25c512fd958a70738aa8f72");
    assert_eq!(hex(&md5(&[b'x'; 56])), "668a72d5ba17f08e62dabcafad6db14b");
    assert_eq!(hex(&md5(&[b'x'; 64])), "c1bb4f81d892b2d57947682aeb252456");
    assert_eq!(hex(&md5(&vec![b'a'; 1_000_000])), "7707d6ae4e027c70eea2a935c2296f21");
}
