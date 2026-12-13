import Verissl.Spec.Bytes

/-!
# X25519 specification (RFC 7748)

A direct transcription of RFC 7748, *Elliptic Curves for Security*, January 2016, section 5, for
X25519. Field elements are natural numbers below p and every operation is reduced modulo p, as the
RFC requires. Like the other specs, this is trusted and independent of the Rust code and of Aeneas.
-/

namespace Spec.X25519

/-- The prime 2²⁵⁵ − 19. -/
def p : Nat := 2 ^ 255 - 19

/-- (A − 2) / 4 for Curve25519. -/
def a24 : Nat := 121665

/-- `decodeUCoordinate` with bits = 255: the most significant bit of the last byte is ignored. -/
def decodeUCoordinate (u : List Byte) : Nat :=
  leBytesToNum (u.take 31 ++ [u[31]! &&& 127])

/-- `encodeUCoordinate`: the value modulo p as 32 little-endian bytes. -/
def encodeUCoordinate (u : Nat) : List Byte :=
  (List.range 32).map fun i => BitVec.ofNat 8 (u % p / 256 ^ i)

/-- `decodeScalar25519`: clear the three low bits and the top bit, set bit 254. -/
def decodeScalar25519 (k : List Byte) : Nat :=
  leBytesToNum ((k.set 0 (k[0]! &&& 248)).set 31 ((k[31]! &&& 127) ||| 64))

/-- `cswap(swap, x_2, x_3)`: exchange the two values when swap is 1. -/
def cswap (swap a b : Nat) : Nat × Nat := if swap = 1 then (b, a) else (a, b)

/-- z^e modulo p by square-and-multiply over the bits of e from bit `n − 1` down. -/
def powMod (z e n : Nat) : Nat :=
  (List.range n).reverse.foldl (init := 1) fun r i =>
    let r := r * r % p
    if e.testBit i then r * z % p else r

/-- The ladder state (x₂, z₂, x₃, z₃, swap). -/
structure State where
  x2 : Nat
  z2 : Nat
  x3 : Nat
  z3 : Nat
  swap : Nat

/-- One iteration of the ladder loop of section 5, for bit `t` of the scalar `k`. -/
def ladderStep (k x1 : Nat) (s : State) (t : Nat) : State :=
  let kt := (k >>> t) &&& 1
  let swap := s.swap ^^^ kt
  let (x2, x3) := cswap swap s.x2 s.x3
  let (z2, z3) := cswap swap s.z2 s.z3
  let A := (x2 + z2) % p
  let AA := A * A % p
  let B := (x2 + p - z2) % p
  let BB := B * B % p
  let E := (AA + p - BB) % p
  let C := (x3 + z3) % p
  let D := (x3 + p - z3) % p
  let DA := D * A % p
  let CB := C * B % p
  ⟨AA * BB % p, E * ((AA + a24 * E) % p) % p, (DA + CB) * (DA + CB) % p,
    x1 * ((DA + p - CB) * (DA + p - CB) % p) % p, kt⟩

/-- `X25519(k, u)`: the Montgomery ladder over bits 254 … 0 of the decoded scalar, then
x₂ · z₂^(p − 2). -/
def x25519 (k u : List Byte) : List Byte :=
  let k := decodeScalar25519 k
  let x1 := decodeUCoordinate u % p
  let s := (List.range 255).reverse.foldl (ladderStep k x1) ⟨1, 0, x1, 1, 0⟩
  let (x2, _) := cswap s.swap s.x2 s.x3
  let (z2, _) := cswap s.swap s.z2 s.z3
  encodeUCoordinate (x2 * powMod z2 (p - 2) 255 % p)

end Spec.X25519
