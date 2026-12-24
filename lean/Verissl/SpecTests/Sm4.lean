import Verissl.Spec.Sm4

/-!
Checks the SM4 specification against the standard's first example (GB/T 32907-2016 appendix A,
draft-ribose-cfrg-sm4 appendix A.1), its first round key and its decryption, and against
`openssl enc -sm4-ecb -nopad` for a three-block ECB message with a trailing partial block.
-/

namespace Sm4Tests
open Spec Spec.Sm4

def unhex (s : String) : List Byte :=
  let d := fun (c : Char) => if c.toNat ≤ 57 then c.toNat - 48 else c.toNat - 87
  let cs := s.toList
  (List.range (cs.length / 2)).map fun i => BitVec.ofNat 8 (16 * d cs[2 * i]! + d cs[2 * i + 1]!)

def k1 : List Byte := unhex "0123456789abcdeffedcba9876543210"

#guard (roundKeys k1)[0]! = 0xf12186f9
#guard (roundKeys k1)[31]! = 0x9124a012
#guard hex (encrypt k1 k1) = "681edf34d206965e86b3e94f536e4246"
#guard decrypt k1 (unhex "681edf34d206965e86b3e94f536e4246") = k1

def k2 : List Byte := unhex "000102030405060708090a0b0c0d0e0f"
def m2 : List Byte :=
  unhex "0b30557a9fc4e90e33587da2c7ec11365b80a5caef14395e83a8cdf2173c6186abd0f51a3f6489aed3f81d42678cb1d6"
def c2 : String := "c95f9444ed7106c5768197999a425d1b36eebd4daab68be3e7aecb4bea31d31325a4b248fc1cfee90dd7d2b00d62d6d9"

#guard hex (ecbEncrypt k2 m2) = c2
#guard hex (ecbEncrypt k2 (m2 ++ [1, 2, 3])) = c2
#guard ecbDecrypt k2 (unhex c2) = m2

end Sm4Tests
