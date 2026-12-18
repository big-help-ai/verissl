import Verissl.Spec.Md5

/-!
Checks the MD5 specification against RFC 1321's test suite (appendix A.5) and the padding
boundaries (references from the system's `md5`).
-/

open Spec Spec.Md5

#guard hex (hash []) = "d41d8cd98f00b204e9800998ecf8427e"
#guard hex (hash (ascii "a")) = "0cc175b9c0f1b6a831c399e269772661"
#guard hex (hash (ascii "abc")) = "900150983cd24fb0d6963f7d28e17f72"
#guard hex (hash (ascii "message digest")) = "f96b697d7cb7938d525a2f31aaf161d0"
#guard hex (hash (ascii "abcdefghijklmnopqrstuvwxyz")) = "c3fcd3d76192e4007dfb496cca67e13b"
#guard hex (hash (ascii "12345678901234567890123456789012345678901234567890123456789012345678901234567890")) =
  "57edf4a22be3c955ac49da2e2107b67a"
#guard hex (hash (List.replicate 55 (0x78 : Byte))) = "04364420e25c512fd958a70738aa8f72"
#guard hex (hash (List.replicate 56 (0x78 : Byte))) = "668a72d5ba17f08e62dabcafad6db14b"
#guard hex (hash (List.replicate 64 (0x78 : Byte))) = "c1bb4f81d892b2d57947682aeb252456"
