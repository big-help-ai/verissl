import Verissl.Spec.Bytes

/-!
# RIPEMD-160 specification

A transcription of RIPEMD-160 from H. Dobbertin, A. Bosselaers and B. Preneel, *RIPEMD-160: A
Strengthened Version of RIPEMD*, Fast Software Encryption 1996 (the pseudocode of its appendix A;
the same algorithm is ISO/IEC 10118-3 dedicated hash function 1). Words are `BitVec 32`, so `+` is
addition modulo 2³²; message words and the output are little-endian, and the message is padded as
in MD4/MD5 (a 1 bit, zeros to 448 mod 512 bits, the 64-bit length low byte first).

Independent of the Rust code and of Aeneas.
-/

namespace Spec.Ripemd160

/-- The nonlinear function of step j (0 ≤ j ≤ 79); the right line uses f(79 − j). -/
def f (j : Nat) (x y z : Word) : Word :=
  if j ≤ 15 then x ^^^ y ^^^ z
  else if j ≤ 31 then (x &&& y) ||| (~~~x &&& z)
  else if j ≤ 47 then (x ||| ~~~y) ^^^ z
  else if j ≤ 63 then (x &&& z) ||| (y &&& ~~~z)
  else x ^^^ (y ||| ~~~z)

/-- The added constants of the left line (K) and the right line (K'). -/
def K (j : Nat) : Word :=
  if j ≤ 15 then 0x00000000 else if j ≤ 31 then 0x5a827999 else if j ≤ 47 then 0x6ed9eba1
  else if j ≤ 63 then 0x8f1bbcdc else 0xa953fd4e

def K' (j : Nat) : Word :=
  if j ≤ 15 then 0x50a28be6 else if j ≤ 31 then 0x5c4dd124 else if j ≤ 47 then 0x6d703ef3
  else if j ≤ 63 then 0x7a6d76e9 else 0x00000000

/-- Selection of message words: r (left line) and r' (right line). -/
def r : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  7, 4, 13, 1, 10, 6, 15, 3, 12, 0, 9, 5, 2, 14, 11, 8,
  3, 10, 14, 4, 9, 15, 8, 1, 2, 7, 0, 6, 13, 11, 5, 12,
  1, 9, 11, 10, 0, 8, 12, 4, 13, 3, 7, 15, 14, 5, 6, 2,
  4, 0, 5, 9, 7, 12, 2, 10, 14, 1, 3, 8, 11, 6, 15, 13]

def r' : List Nat := [
  5, 14, 7, 0, 9, 2, 11, 4, 13, 6, 15, 8, 1, 10, 3, 12,
  6, 11, 3, 7, 0, 13, 5, 10, 14, 15, 8, 12, 4, 9, 1, 2,
  15, 5, 1, 3, 7, 14, 6, 9, 11, 8, 12, 2, 10, 0, 4, 13,
  8, 6, 4, 1, 3, 11, 15, 0, 5, 12, 2, 13, 9, 7, 10, 14,
  12, 15, 10, 4, 1, 5, 8, 7, 6, 2, 13, 14, 0, 3, 9, 11]

/-- Amounts of left rotation: s (left line) and s' (right line). -/
def s : List Nat := [
  11, 14, 15, 12, 5, 8, 7, 9, 11, 13, 14, 15, 6, 7, 9, 8,
  7, 6, 8, 13, 11, 9, 7, 15, 7, 12, 15, 9, 11, 7, 13, 12,
  11, 13, 6, 7, 14, 9, 13, 15, 14, 8, 13, 6, 5, 12, 7, 5,
  11, 12, 14, 15, 14, 15, 9, 8, 9, 14, 5, 6, 8, 6, 5, 12,
  9, 15, 5, 11, 6, 8, 13, 12, 5, 12, 13, 14, 11, 8, 5, 6]

def s' : List Nat := [
  8, 9, 9, 11, 13, 15, 15, 5, 7, 7, 8, 11, 14, 14, 12, 6,
  9, 13, 15, 7, 12, 8, 9, 11, 7, 7, 12, 7, 6, 15, 13, 11,
  9, 7, 15, 11, 8, 6, 6, 14, 12, 13, 5, 14, 13, 13, 7, 5,
  15, 5, 8, 11, 14, 14, 6, 14, 6, 9, 12, 9, 12, 5, 15, 8,
  8, 5, 12, 9, 12, 5, 14, 6, 8, 13, 6, 5, 15, 13, 11, 11]

/-- The initial value. -/
def h₀ : List Word := [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]

/-- The message, the byte 0x80, zeros up to 56 mod 64 bytes, then the length in bits as a 64-bit
little-endian number. -/
def pad (M : List Byte) : List Byte :=
  M ++ [0x80] ++ List.replicate ((119 - M.length % 64) % 64) 0 ++ u64ToLE (BitVec.ofNat 64 (8 * M.length))

/-- One step on (A, B, C, D, E): T := rol_s(A + f(B, C, D) + X + K) + E; A := E; E := D;
D := rol₁₀(C); C := B; B := T. -/
def step (v : List Word) (fj : Nat) (X K : Word) (sj : Nat) : List Word :=
  let A := v[0]!; let B := v[1]!; let C := v[2]!; let D := v[3]!; let E := v[4]!
  let T := (A + f fj B C D + X + K).rotateLeft sj + E
  [E, T, B, C.rotateLeft 10, D]

/-- One 16-word block: the left and right lines from h, then the combination. -/
def compress (h : List Word) (block : List Byte) : List Word :=
  let X := (List.range 16).map (wordLEAt block)
  let L := (List.range 80).foldl (fun v j => step v j X[r[j]!]! (K j) s[j]!) h
  let R := (List.range 80).foldl (fun v j => step v (79 - j) X[r'[j]!]! (K' j) s'[j]!) h
  [h[1]! + L[2]! + R[3]!, h[2]! + L[3]! + R[4]!, h[3]! + L[4]! + R[0]!, h[4]! + L[0]! + R[1]!,
   h[0]! + L[1]! + R[2]!]

/-- RIPEMD-160 of a byte message (its length in bits must be below 2⁶⁴). -/
def hash (M : List Byte) : List Byte :=
  ((blocks 64 (pad M)).foldl compress h₀).flatMap wordToLE

end Spec.Ripemd160
