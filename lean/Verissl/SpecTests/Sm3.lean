import Verissl.Spec.Sm3

/-!
Checks the SM3 specification against the standard's two examples (draft-sca-cfrg-sm3 appendix A)
and against `openssl dgst -sm3` for the empty message and the padding boundaries.
-/

open Spec Spec.Sm3

#guard hex (hash (ascii "abc")) = "66c7f0f462eeedd9d1f2d46bdc10e4e24167c4875cf2f7a2297da02b8f4ba8e0"
#guard hex (hash (ascii "abcdabcdabcdabcdabcdabcdabcdabcdabcdabcdabcdabcdabcdabcdabcdabcd")) =
  "debe9ff92275b8a138604889c18e5a4d6fdb70e5387e5765293dcba39c0c5732"
#guard hex (hash []) = "1ab21d8355cfa17f8e61194831e81a8f22bec8c728fefb747ed035eb5082aa2b"
#guard hex (hash (List.replicate 55 (0x78 : Byte))) = "ff8f8d58b95a1f90e39d96f739fa873eee33c0a80e59c7bbbf184eb7d9b1f112"
#guard hex (hash (List.replicate 56 (0x78 : Byte))) = "c4c1c6206d36c325e66ae5432948b26f04acff8dfc0ea2606a79d59b83a16d61"
#guard hex (hash (List.replicate 64 (0x78 : Byte))) = "ad6af8cbe6a5a10beac0ecd1df9fa779228553fd7ead00313765349b32bd81ce"
