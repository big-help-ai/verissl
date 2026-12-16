import Verissl.Spec.Sha1

/-!
Checks the SHA-1 specification itself against the FIPS 180-4 / NIST examples and the padding
boundaries (references from `shasum -a 1`), so a typo in the spec cannot hide behind the proofs.
-/

open Spec Spec.Sha1

#guard hex (hash []) = "da39a3ee5e6b4b0d3255bfef95601890afd80709"
#guard hex (hash (ascii "abc")) = "a9993e364706816aba3e25717850c26c9cd0d89d"
#guard hex (hash (ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) =
  "84983e441c3bd26ebaae4aa1f95129e5e54670f1"
#guard hex (hash (List.replicate 55 (0x78 : Byte))) = "cef734ba81a024479e09eb5a75b6ddae62e6abf1"
#guard hex (hash (List.replicate 56 (0x78 : Byte))) = "901305367c259952f4e7af8323f480d59f81335b"
#guard hex (hash (List.replicate 64 (0x78 : Byte))) = "bb2fa3ee7afb9f54c6dfb5d021f14b1ffe40c163"
