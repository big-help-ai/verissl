import Verissl.Spec.Sha256

/-!
# SM3 specification

A transcription of the SM3 hash function, GB/T 32905-2016, from its English text in
draft-sca-cfrg-sm3-02 (*The SM3 Cryptographic Hash Function*, S. Shen, X. Lee, R. Tse, W. Wong,
Y. Yang), whose section numbers are used here. Words are `BitVec 32`, so `+` is addition modulo 2³².

SM3 pads a message exactly as SHA-256 does (section 5.2 gives the same rule: a 1 bit, zeros to 448
mod 512 bits, the 64-bit big-endian length), so this file uses `Spec.Sha256.pad`. Independent of the
Rust code and of Aeneas.
-/

namespace Spec.Sm3

def ROTL (n : Nat) (x : Word) : Word := x.rotateLeft n

/-! ## 4.1 Initial value -/

def IV : List Word :=
  [0x7380166f, 0x4914b2b9, 0x172442d7, 0xda8a0600, 0xa96f30bc, 0x163138aa, 0xe38dee4d, 0xb0fb0e4e]

/-! ## 4.2 Constants -/

def T (j : Nat) : Word := if j ≤ 15 then 0x79cc4519 else 0x7a879d8a

/-! ## 4.3 Boolean functions -/

def FF (j : Nat) (X Y Z : Word) : Word :=
  if j ≤ 15 then X ^^^ Y ^^^ Z else (X &&& Y) ||| (X &&& Z) ||| (Y &&& Z)

def GG (j : Nat) (X Y Z : Word) : Word :=
  if j ≤ 15 then X ^^^ Y ^^^ Z else (X &&& Y) ||| (~~~X &&& Z)

/-! ## 4.4 Permutations -/

def P0 (X : Word) : Word := X ^^^ ROTL 9 X ^^^ ROTL 17 X
def P1 (X : Word) : Word := X ^^^ ROTL 15 X ^^^ ROTL 23 X

/-! ## 5.3.2 Message expansion -/

/-- W₀ … W₆₇ of one block. W'_j = W_j ⊕ W_{j+4} is used directly in `compress`. -/
def expand (block : List Byte) : List Word :=
  (List.range 68).foldl (init := []) fun W j =>
    W ++ [if j < 16 then wordBEAt block j
          else P1 (W[j - 16]! ^^^ W[j - 9]! ^^^ ROTL 15 W[j - 3]!) ^^^ ROTL 7 W[j - 13]! ^^^ W[j - 6]!]

/-! ## 5.3.3 Compression function -/

/-- Round j on A … H, with Wj = W_j and W'j = W'_j. -/
def round (v : List Word) (j : Nat) (Wj W'j : Word) : List Word :=
  let A := v[0]!; let B := v[1]!; let C := v[2]!; let D := v[3]!
  let E := v[4]!; let F := v[5]!; let G := v[6]!; let H := v[7]!
  let SS1 := ROTL 7 (ROTL 12 A + E + ROTL (j % 32) (T j))
  let SS2 := SS1 ^^^ ROTL 12 A
  let TT1 := FF j A B C + D + SS2 + W'j
  let TT2 := GG j E F G + H + SS1 + Wj
  [TT1, A, ROTL 9 B, C, P0 TT2, E, ROTL 19 F, G]

/-- CF(V, B): the 64 rounds, then V ⊕ ABCDEFGH. -/
def compress (V : List Word) (block : List Byte) : List Word :=
  let W := expand block
  let v := (List.range 64).foldl (fun v j => round v j W[j]! (W[j]! ^^^ W[j + 4]!)) V
  List.zipWith (· ^^^ ·) V v

/-! ## 5.3.1 Iteration and 5.4 output -/

/-- SM3 of a byte message (its length in bits must be below 2⁶⁴). -/
def hash (M : List Byte) : List Byte :=
  ((blocks 64 (Sha256.pad M)).foldl compress IV).flatMap wordToBE

end Spec.Sm3
