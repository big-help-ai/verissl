import Verissl.Spec.Chacha20

/-!
Checks the ChaCha20 specification against RFC 8439: the quarter round (2.1.1), the block function
(2.3.2) and the encryption example (2.4.2), which ends in a partial block.
-/

open Spec Spec.Chacha20

#guard quarterRound 0x11111111 0x01020304 0x9b8d6f43 0x01234567 =
  (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb)

def key0to31 : List Byte := (List.range 32).map (BitVec.ofNat 8)

#guard hex (block key0to31 1 [0, 0, 0, 0x09, 0, 0, 0, 0x4a, 0, 0, 0, 0]) =
  "10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e" ++
  "d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e"

#guard hex (encrypt key0to31 1 [0, 0, 0, 0, 0, 0, 0, 0x4a, 0, 0, 0, 0]
    (ascii "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.")) =
  "6e2e359a2568f98041ba0728dd0d6981e97e7aec1d4360c20a27afccfd9fae0b" ++
  "f91b65c5524733ab8f593dabcd62b3571639d624e65152ab8f530c359f0861d8" ++
  "07ca0dbf500d6a6156a38e088a22b65e52bc514d16ccf806818ce91ab7793736" ++
  "5af90bbf74a35be6b40b8eedf2785e42874d"
