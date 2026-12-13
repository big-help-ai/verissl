import Verissl.Spec.Poly1305

/-!
Checks the Poly1305 specification against RFC 8439 section 2.5.2, and against `openssl mac Poly1305`
for keys and messages of 0xff bytes, where r is clamped hardest and a 33-byte message ends in a
one-byte block.
-/

open Spec Spec.Poly1305

/-- A hex string as bytes. -/
def unhex (s : String) : List Byte :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let cs := s.toList
  (List.range (cs.length / 2)).map fun i => BitVec.ofNat 8 (16 * d cs[2 * i]! + d cs[2 * i + 1]!)

#guard hex (mac (ascii "Cryptographic Forum Research Group")
    (unhex "85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b")) =
  "a8061dc1305136c6c22b8baf0c0127a9"

#guard hex (mac (List.replicate 33 0xff) (List.replicate 32 0xff)) = "86fa6a437bf4ec24a274504dc37495bc"
#guard hex (mac (List.replicate 16 0xff) (List.replicate 16 0xff ++ List.replicate 16 0)) =
  "fcffff17faffff17faffff17faffff17"
#guard hex (mac [] (List.replicate 16 0xff ++ List.replicate 16 0)) = "00000000000000000000000000000000"
