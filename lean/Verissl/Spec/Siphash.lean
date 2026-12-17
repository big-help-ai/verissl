import Verissl.Spec.Bytes

/-!
# SipHash specification

A transcription of SipHash-c-d from J.-P. Aumasson and D. J. Bernstein, *SipHash: a fast short-input
PRF*, INDOCRYPT 2012, sections 2.1 and 2.2, for any number of compression rounds c and
finalization rounds d. The 16-byte output variant is not in the paper; it follows the authors'
reference implementation (`siphash.c`: v₁ ^= 0xee at initialization, v₂ ^= 0xee instead of 0xff,
then a second output word after v₁ ^= 0xdd and d more rounds). This is what OpenSSL's SIPHASH MAC
computes with its `size` (8 or 16), `c-rounds` and `d-rounds` parameters.

Words are `BitVec 64`, so `+` is addition modulo 2⁶⁴. Independent of the Rust code and of Aeneas.
-/

namespace Spec.Siphash

abbrev W := BitVec 64

def ROTL (n : Nat) (x : W) : W := x.rotateLeft n

/-- 2.1 SipRound, in the order the paper lists its steps. -/
def sipRound (v : List W) : List W :=
  let v0 := v[0]!; let v1 := v[1]!; let v2 := v[2]!; let v3 := v[3]!
  let v0 := v0 + v1;      let v2 := v2 + v3
  let v1 := ROTL 13 v1;   let v3 := ROTL 16 v3
  let v1 := v1 ^^^ v0;    let v3 := v3 ^^^ v2
  let v0 := ROTL 32 v0
  let v2 := v2 + v1;      let v0 := v0 + v3
  let v1 := ROTL 17 v1;   let v3 := ROTL 21 v3
  let v1 := v1 ^^^ v2;    let v3 := v3 ^^^ v0
  let v2 := ROTL 32 v2
  [v0, v1, v2, v3]

/-- A 64-bit word from bytes, least significant first. -/
def le64 (b : List Byte) : W := BitVec.ofNat 64 (leBytesToNum b)

/-- The 8 bytes of a word, least significant first. -/
def toLE64 (x : W) : List Byte := (List.range 8).map fun i => x.extractLsb' (8 * i) 8

/-- 2.2 Initialization from the 16-byte key k = k₀ ‖ k₁ (`wide` for the 16-byte output). -/
def init (k : List Byte) (wide : Bool) : List W :=
  let k0 := le64 (k.take 8); let k1 := le64 (k.drop 8)
  [k0 ^^^ 0x736f6d6570736575, k1 ^^^ 0x646f72616e646f6d ^^^ (if wide then 0xee else 0),
   k0 ^^^ 0x6c7967656e657261, k1 ^^^ 0x7465646279746573]

/-- 2.2 The message padded with zero bytes to a length of 7 mod 8, then one byte holding its length
mod 256; it is then read as 64-bit little-endian words m₀ … m_w. -/
def pad (m : List Byte) : List Byte :=
  m ++ List.replicate ((7 - m.length % 8) % 8) 0 ++ [BitVec.ofNat 8 m.length]

/-- 2.2 Compression of one word mᵢ: v₃ ^= mᵢ, c SipRounds, v₀ ^= mᵢ. -/
def compress (c : Nat) (v : List W) (m : W) : List W :=
  let s := Nat.repeat sipRound c [v[0]!, v[1]!, v[2]!, v[3]! ^^^ m]
  [s[0]! ^^^ m, s[1]!, s[2]!, s[3]!]

/-- The state after compressing every word of the padded message. -/
def absorb (c : Nat) (v : List W) (m : List Byte) : List W :=
  ((blocks 8 (pad m)).map le64).foldl (compress c) v

/-- XOR of the four state words. -/
def fold (s : List W) : W := s[0]! ^^^ s[1]! ^^^ s[2]! ^^^ s[3]!

/-- SipHash-c-d with an 8-byte output (2.2 finalization: v₂ ^= 0xff, d SipRounds). -/
def mac (c d : Nat) (k m : List Byte) : List Byte :=
  let v := absorb c (init k false) m
  toLE64 (fold (Nat.repeat sipRound d [v[0]!, v[1]!, v[2]! ^^^ 0xff, v[3]!]))

/-- SipHash-c-d with a 16-byte output (reference implementation). -/
def mac128 (c d : Nat) (k m : List Byte) : List Byte :=
  let v := absorb c (init k true) m
  let s := Nat.repeat sipRound d [v[0]!, v[1]!, v[2]! ^^^ 0xee, v[3]!]
  let s' := Nat.repeat sipRound d [s[0]!, s[1]! ^^^ 0xdd, s[2]!, s[3]!]
  toLE64 (fold s) ++ toLE64 (fold s')

end Spec.Siphash
