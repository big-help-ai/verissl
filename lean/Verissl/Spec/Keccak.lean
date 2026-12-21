import Verissl.Spec.Bytes

/-!
# Keccak and SHA-3 specification (FIPS 202)

A transcription of FIPS PUB 202, *SHA-3 Standard: Permutation-Based Hash and Extendable-Output
Functions*, August 2015, for b = 1600 (w = 64) and messages of whole bytes. Section numbers refer
to that document. The state is kept as 25 lanes `BitVec 64`, lane x + 5y holding the bits
A[x, y, 0 … 63] (bit z is bit z of the lane); bytes map to lanes little-endian (appendix B.1).

The round constants and ρ offsets are computed here by the standard's own algorithms (2, 5 and 6),
not copied from a table. Byte-level padding follows appendix B.2: after the message come the
domain bits and the first bit of pad10*1 in one byte `ds` (0x06 for SHA-3, 0x1F for SHAKE), then
zeros, and the last byte of the block gets 0x80. `ds` = 0x01 gives the original Keccak and 0x04
OpenSSL's KECCAK-KMAC digests.
-/

namespace Spec.Keccak

abbrev Lane := BitVec 64

/-! ## 3.2.1 θ -/

def theta (A : List Lane) : List Lane :=
  let C := (List.range 5).map fun x => A[x]! ^^^ A[x + 5]! ^^^ A[x + 10]! ^^^ A[x + 15]! ^^^ A[x + 20]!
  let D := (List.range 5).map fun x => C[(x + 4) % 5]! ^^^ C[(x + 1) % 5]!.rotateLeft 1
  (List.range 25).map fun j => A[j]! ^^^ D[j % 5]!

/-! ## 3.2.2 ρ (algorithm 2) -/

/-- The rotation offset of each lane: lane (0, 0) is not rotated; starting from (x, y) = (1, 0),
step t gives (t + 1)(t + 2)/2 mod 64, then (x, y) := (y, (2x + 3y) mod 5). -/
def rhoOffsets : List Nat :=
  ((List.range 24).foldl (fun (acc : List Nat × Nat × Nat) t =>
    let (o, x, y) := acc
    (o.set (x + 5 * y) ((t + 1) * (t + 2) / 2 % 64), y, (2 * x + 3 * y) % 5))
    (List.replicate 25 0, 1, 0)).1

def rho (A : List Lane) : List Lane := (List.range 25).map fun j => A[j]!.rotateLeft rhoOffsets[j]!

/-! ## 3.2.3 π: A'[x, y] = A[(x + 3y) mod 5, x] -/

def pi (A : List Lane) : List Lane :=
  (List.range 25).map fun j => A[(j % 5 + 3 * (j / 5)) % 5 + 5 * (j % 5)]!

/-! ## 3.2.4 χ -/

def chi (A : List Lane) : List Lane :=
  (List.range 25).map fun j =>
    A[j]! ^^^ (~~~A[(j % 5 + 1) % 5 + 5 * (j / 5)]! &&& A[(j % 5 + 2) % 5 + 5 * (j / 5)]!)

/-! ## 3.2.5 ι (algorithms 5 and 6) -/

/-- rc(t): the output of the LFSR with feedback polynomial x⁸ + x⁶ + x⁵ + x⁴ + 1. -/
def rc (t : Nat) : Bool :=
  if t % 255 = 0 then true else
  let R := (List.range (t % 255)).foldl (fun (R : List Bool) _ =>
    let R := false :: R
    let r8 := R[8]!
    (((R.set 0 (R[0]! ^^ r8)).set 4 (R[4]! ^^ r8)).set 5 (R[5]! ^^ r8)).set 6 (R[6]! ^^ r8) |>.take 8)
    [true, false, false, false, false, false, false, false]
  R[0]!

/-- The round constant of round ir: bit 2ʲ − 1 is rc(j + 7·ir), for j = 0 … 6. -/
def RC (ir : Nat) : Lane :=
  (List.range 7).foldl (fun acc j => if rc (j + 7 * ir) then acc ||| (1#64 <<< (2 ^ j - 1)) else acc) 0

def iota (A : List Lane) (ir : Nat) : List Lane := A.set 0 (A[0]! ^^^ RC ir)

/-! ## 3.3 Keccak-f[1600] = Keccak-p[1600, 24] -/

def rnd (A : List Lane) (ir : Nat) : List Lane := iota (chi (pi (rho (theta A)))) ir

def keccakF (A : List Lane) : List Lane := (List.range 24).foldl rnd A

/-! ## Bytes and lanes (appendix B.1) -/

def lanes (S : List Byte) : List Lane :=
  (List.range 25).map fun i => BitVec.ofNat 64 (leBytesToNum ((S.drop (8 * i)).take 8))

def toBytes (A : List Lane) : List Byte := A.flatMap u64ToLE

/-! ## 4 The sponge construction (algorithm 8), on bytes -/

/-- The message, then `ds` and zeros up to a multiple of `rate` bytes, with the last byte XOR
0x80 (when `ds` falls in the last byte it is ds ⊕ 0x80, e.g. 0x86 for SHA-3; appendix B.2). -/
def pad (rate : Nat) (ds : Byte) (M : List Byte) : List Byte :=
  let q := rate - M.length % rate
  let T := ds :: List.replicate (q - 1) 0
  M ++ T.set (q - 1) (T[q - 1]! ^^^ 0x80)

/-- S := f(S ⊕ (Pᵢ ‖ 0ᶜ)) for each `rate`-byte block of the padded message, from S = 0. -/
def absorb (rate : Nat) (P : List Byte) : List Lane :=
  (blocks rate P).foldl (fun A B => keccakF (List.zipWith (· ^^^ ·) A (lanes (B ++ List.replicate (200 - rate) 0))))
    (List.replicate 25 0)

/-- `d` output bytes: the first `rate` bytes of S, f(S), f(f(S)), … concatenated and truncated. -/
def sponge (rate : Nat) (ds : Byte) (M : List Byte) (d : Nat) : List Byte :=
  let S := absorb rate (pad rate ds M)
  ((List.range (d / rate + 1)).flatMap fun k => (toBytes (Nat.repeat keccakF k S)).take rate).take d

/-! ## 6 The SHA-3 functions and the XOFs -/

def sha3_224 (M : List Byte) : List Byte := sponge 144 0x06 M 28
def sha3_256 (M : List Byte) : List Byte := sponge 136 0x06 M 32
def sha3_384 (M : List Byte) : List Byte := sponge 104 0x06 M 48
def sha3_512 (M : List Byte) : List Byte := sponge 72 0x06 M 64
def shake128 (M : List Byte) (d : Nat) : List Byte := sponge 168 0x1f M d
def shake256 (M : List Byte) (d : Nat) : List Byte := sponge 136 0x1f M d

end Spec.Keccak
