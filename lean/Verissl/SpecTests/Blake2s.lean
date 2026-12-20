import Verissl.Spec.Blake2s

/-!
Checks the BLAKE2s specification against RFC 7693 appendix B, the keyed vector of the BLAKE2
reference test suite, and Python's hashlib.blake2s for salts, personalizations and short outputs.
-/

open Spec Spec.Blake2s

namespace Blake2sTests

def z8 : List Byte := List.replicate 8 0
def bs (l : List Nat) : List Byte := l.map (BitVec.ofNat 8)
def msg (n : Nat) : List Byte := (List.range n).map fun i => BitVec.ofNat 8 ((i * 37 + 5) % 256)

#guard hex (hash [] z8 z8 32 (ascii "abc")) = "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982"
#guard hex (hash [] z8 z8 32 []) = "69217a3079908094e11121d042354a7c1f55b6482ca1a51e1b250dfd1ed0eef9"
#guard hex (hash (bs (List.range 32)) z8 z8 32 []) =
  "48a8997da407876b3d79c0d92325ad3b89cbb754d86ab71aee047ad345fd2c49"
#guard hex (hash [] z8 z8 16 (msg 3)) = "14d15ad420ffd20f681fb22097a2a955"
#guard hex (hash [] z8 z8 32 (msg 65)) = "2584439fcdf52e8b1f71b35fea5382f5fc61252ee214a1ca8c1b20b768efac10"
#guard hex (hash (bs (List.range 32)) z8 z8 32 (msg 64)) =
  "f1ce04980dffadf1ea7a2a97e6b9ca18619db3476065cc45c149e4856d7fa433"
#guard hex (hash (bs (List.range 17)) (bs (List.range' 1 8)) (bs (List.range' 9 8)) 32 (msg 63)) =
  "1f7049f7739fb353c7f6d7a252133d050920c0de499a10906d98351cb1cc0ff1"

end Blake2sTests
