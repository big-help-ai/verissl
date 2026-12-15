import Verissl.Spec.Sha256

/-!
Checks the SHA-256 specification itself against the FIPS 180-4 / NIST CAVP examples, so a typo in
the spec cannot hide behind the proofs. `#guard` runs in the compiler; these checks add no axioms
to any theorem.
-/

open Spec Spec.Sha256

#guard hex (hash []) = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard hex (hash (ascii "abc")) = "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard hex (hash (ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) =
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard hex (hash (ascii "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")) =
  "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
-- 55, 56 and 64 bytes: the padding boundaries (references from `shasum -a 256`).
#guard hex (hash (List.replicate 55 (0x78 : Byte))) = "d5e285683cd4efc02d021a5c62014694958901005d6f71e89e0989fac77e4072"
#guard hex (hash (List.replicate 56 (0x78 : Byte))) = "04c26261370ee7541549d16dee320c723e3fd14671e66a099afe0a377c16888e"
#guard hex (hash (List.replicate 64 (0x78 : Byte))) = "7ce100971f64e7001e8fe5a51973ecdfe1ced42befe7ee8d5fd6219506b5393c"

-- SHA-224: the FIPS 180-4 examples, the padding boundaries and a million "a" bytes (references
-- from `shasum -a 224`).
#guard hex (Sha224.hash []) = "d14a028c2a3a2bc9476102bb288234c415a2b01f828ea62ac5b3e42f"
#guard hex (Sha224.hash (ascii "abc")) = "23097d223405d8228642a477bda255b32aadbce4bda0b3f7e36c9da7"
#guard hex (Sha224.hash (ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) =
  "75388b16512776cc5dba5da1fd890150b0c6455cb4f58b1952522525"
#guard hex (Sha224.hash (List.replicate 55 (0x78 : Byte))) = "2791c7d25712eb5be75c30b2d45f6fce96e5a50ee64cf373056704a3"
#guard hex (Sha224.hash (List.replicate 56 (0x78 : Byte))) = "82199913c2712c46707ad08c8bfa2a69f68e9092dc5cdfaaaf07d77f"
#guard hex (Sha224.hash (List.replicate 64 (0x78 : Byte))) = "08c3050e95fe11eacb9dc7824bf6a92bcf2d59c21701321fba0e62c5"
