import Verissl.Spec.Hkdf

/-!
Checks the HKDF-SHA256 specification against RFC 5869 appendix A, test cases 1–3 (the SHA-256
ones): case 2 needs three blocks of output, and case 3 has an empty salt and info.
-/

open Spec Spec.Hkdf

/-- Bytes `a, a+1, …, b`, as the RFC writes its long inputs. -/
def byteRange (a b : Nat) : List Byte := (List.range (b + 1 - a)).map fun i => BitVec.ofNat 8 (a + i)

#guard hex (extract (byteRange 0x00 0x0c) (List.replicate 22 0x0b)) =
  "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5"
#guard hex (expand (extract (byteRange 0x00 0x0c) (List.replicate 22 0x0b)) (byteRange 0xf0 0xf9) 42) =
  "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"

#guard hex (extract (byteRange 0x60 0xaf) (byteRange 0x00 0x4f)) =
  "06a6b88c5853361a06104c9ceb35b45cef760014904671014a193f40c15fc244"
#guard hex (expand (extract (byteRange 0x60 0xaf) (byteRange 0x00 0x4f)) (byteRange 0xb0 0xff) 82) =
  "b11e398dc80327a1c8e7f78c596a49344f012eda2d4efad8a050cc4c19afa97c59045a99cac7827271cb41c65e590e09da3275600c2f09b8367793a9aca3db71cc30c58179ec3e87c14c01d5c1f3434f1d87"

#guard hex (extract [] (List.replicate 22 0x0b)) =
  "19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04"
#guard hex (expand (extract [] (List.replicate 22 0x0b)) [] 42) =
  "8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8"
