import Verissl.Spec.Blake2b

/-!
Checks the BLAKE2b specification against RFC 7693 appendix A and Python's hashlib.blake2b for keys,
salts, personalizations and output lengths.
-/

open Spec Spec.Blake2b

namespace Blake2bTests

def bs (l : List Nat) : List Byte := l.map (BitVec.ofNat 8)
def pad16 (b : List Byte) : List Byte := b ++ List.replicate (16 - b.length) 0
def msg (n : Nat) : List Byte := (List.range n).map fun i => BitVec.ofNat 8 ((i * 37 + 5) % 256)

#guard hex (hash [] (pad16 []) (pad16 []) 64 (ascii "abc")) =
  "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923"
#guard hex (hash [] (pad16 []) (pad16 []) 64 (msg 0)) =
  "786a02f742015903c6c6fd852552d272912f4740e15847618a86e217f71f5419d25e1031afee585313896444934eb04b903a685b1448b755d56f701afe9be2ce"
#guard hex (hash [] (pad16 []) (pad16 []) 32 (msg 3)) =
  "ff9e68616eef0e6ea5c6539bc50dcc0608945391522ed9e44224b0be2186bd4c"
#guard hex (hash [] (pad16 []) (pad16 []) 1 (msg 128)) =
  "cd"
#guard hex (hash [] (pad16 []) (pad16 []) 64 (msg 129)) =
  "9380091edc94d0d006450d3f070b355f7baf917fa289d5dc21d43e06e2692385e44cea1e627841b1c6d085a98156c52f3286bf4d04474ae6b4650b36c7824954"
#guard hex (hash (bs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]) (pad16 []) (pad16 []) 64 (msg 0)) =
  "10ebb67700b1868efb4417987acf4690ae9d972fb7a590c2f02871799aaa4786b5e996e8f0f4eb981fc214b005f42d2ff4233499391653df7aefcbc13fc51568"
#guard hex (hash (bs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]) (pad16 []) (pad16 []) 64 (msg 128)) =
  "2b09c139ddefcd7f917d7e32772cea97bed9d909c35330b758e5f38eae7522db77ce5922bfd96dacca598f05df2ca8b1be964f89697ef5be887da279f0a5339d"
#guard hex (hash (bs [0]) (pad16 []) (pad16 []) 20 (msg 257)) =
  "c85ae7ea685433aa679cb5517cb402dd8575b813"
#guard hex (hash (bs [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]) (pad16 (bs [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])) (pad16 (bs [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32])) 64 (msg 127)) =
  "b226e5127f72e1c90c13099cb6e1c0a9ce7f1deaeca58eb2e54f1e8c4d4832f8165508cef76c6c3534f255f9ff3eeee5e84a669a01e54d94603a009774d4cfe4"

end Blake2bTests
