import Verissl.Spec.Ripemd160

/-!
Checks the RIPEMD-160 specification against the paper's test vectors and the padding boundaries
(references from `openssl dgst -ripemd160`).
-/

open Spec Spec.Ripemd160

#guard hex (hash []) = "9c1185a5c5e9fc54612808977ee8f548b2258d31"
#guard hex (hash (ascii "abc")) = "8eb208f7e05d987a9b044a8e98c6b087f15a0bfc"
#guard hex (hash (ascii "message digest")) = "5d0689ef49d2fae572b881b123a85ffa21595f36"
#guard hex (hash (List.replicate 55 (0x78 : Byte))) = "c35538a4ab9792cab98479aa3ae2cc435c699b64"
#guard hex (hash (List.replicate 56 (0x78 : Byte))) = "af13b5ead9b74a9a6b97c4a612ddfd0baf61ff11"
#guard hex (hash (List.replicate 64 (0x78 : Byte))) = "bab3f04cc25d952a882718636600f5b22307ac41"
