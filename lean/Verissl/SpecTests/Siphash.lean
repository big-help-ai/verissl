import Verissl.Spec.Siphash

/-!
Checks the SipHash specification against the authors' reference vectors (key 00..0f, message
00..(n-1)), all also checked with `openssl mac ... SIPHASH`, and against OpenSSL for other round
counts.
-/

open Spec Spec.Siphash

def key : List Byte := (List.range 16).map (BitVec.ofNat 8)
def msg (n : Nat) : List Byte := (List.range n).map (BitVec.ofNat 8)

#guard hex (mac 2 4 key (msg 0)) = "310e0edd47db6f72"
#guard hex (mac 2 4 key (msg 15)) = "e545be4961ca29a1"
#guard hex (mac 2 4 key (msg 63)) = "724506eb4c328a95"
#guard hex (mac128 2 4 key (msg 0)) = "a3817f04ba25a8e66df67214c7550293"
#guard hex (mac128 2 4 key (msg 15)) = "5493e99933b0a8117e08ec0f97cfc3d9"
#guard hex (mac128 2 4 key (msg 63)) = "5150d1772f50834a503e069a973fbd7c"
-- Other round counts (references from `openssl mac -macopt c-rounds:1 -macopt d-rounds:3 SIPHASH`).
#guard hex (mac 1 3 key (ascii "abc")) = "eb4681afe824ce6f"
#guard hex (mac128 1 3 key (ascii "abc")) = "43753f1546fa1ee8b2d4d501495fd601"
