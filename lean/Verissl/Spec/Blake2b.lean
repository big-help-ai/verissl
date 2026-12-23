import Verissl.Spec.Bytes

/-!
# BLAKE2b specification

A transcription of BLAKE2b from RFC 7693 (M-J. Saarinen, J-P. Aumasson, *The BLAKE2 Cryptographic
Hash and Message Authentication Code (MAC)*, November 2015), sections 2 and 3, whose section numbers
are used here. The RFC fixes the salt and personalization to zero; their place in the parameter
block (words 4 to 7, XORed into h₄ … h₇) is from the BLAKE2 paper (Aumasson, Neves, Wilcox-O'Hearn,
Winnerlein, 2013, section 2.8), and that is what OpenSSL's BLAKE2BMAC `salt` and `custom` set.

Words are `BitVec 64`, little-endian; blocks are 128 bytes, F has 12 rounds and G rotates by 32, 24,
16 and 63 (RFC 7693 sections 2.1 and 3.1). The salt and personalization are 16 bytes each.
Independent of the Rust code and of Aeneas.
-/

namespace Spec.Blake2b

abbrev W := BitVec 64

def ROTR (n : Nat) (x : W) : W := x.rotateRight n

/-! ## 2.6 Initialization vector and 2.7 message schedule -/

def IV : List W :=
  [0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

def SIGMA : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
  [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
  [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
  [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
  [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
  [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
  [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
  [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
  [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]

/-! ## 3.1 Mixing function G (rotations 32, 24, 16, 63 for BLAKE2b) -/

def mix (a b c d x y : W) : W × W × W × W :=
  let a := a + b + x;  let d := ROTR 32 (d ^^^ a)
  let c := c + d;      let b := ROTR 24 (b ^^^ c)
  let a := a + b + y;  let d := ROTR 16 (d ^^^ a)
  let c := c + d;      let b := ROTR 63 (b ^^^ c)
  (a, b, c, d)

def G (v : List W) (a b c d : Nat) (x y : W) : List W :=
  let (va, vb, vc, vd) := mix v[a]! v[b]! v[c]! v[d]! x y
  (((v.set a va).set b vb).set c vc).set d vd

/-! ## 3.2 Compression function F -/

/-- Round i: G on the four columns, then on the four diagonals, with message words chosen by
σ[i mod 10]. -/
def round (v m : List W) (i : Nat) : List W :=
  let s := SIGMA[i % 10]!
  let v := G v 0 4 8 12 m[s[0]!]! m[s[1]!]!
  let v := G v 1 5 9 13 m[s[2]!]! m[s[3]!]!
  let v := G v 2 6 10 14 m[s[4]!]! m[s[5]!]!
  let v := G v 3 7 11 15 m[s[6]!]! m[s[7]!]!
  let v := G v 0 5 10 15 m[s[8]!]! m[s[9]!]!
  let v := G v 1 6 11 12 m[s[10]!]! m[s[11]!]!
  let v := G v 2 7 8 13 m[s[12]!]! m[s[13]!]!
  G v 3 4 9 14 m[s[14]!]! m[s[15]!]!

/-- F(h, m, t, f) with the 128-bit byte counter t and the final-block flag f; BLAKE2b has 12
rounds (rounds 10 and 11 use σ₀ and σ₁ again). -/
def F (h m : List W) (t : Nat) (f : Bool) : List W :=
  let v := h ++ IV
  let v := v.set 12 (v[12]! ^^^ BitVec.ofNat 64 t)
  let v := v.set 13 (v[13]! ^^^ BitVec.ofNat 64 (t / 2 ^ 64))
  let v := if f then v.set 14 (v[14]! ^^^ 0xffffffffffffffff) else v
  let v := (List.range 12).foldl (fun v i => round v m i) v
  (List.range 8).map fun i => h[i]! ^^^ v[i]! ^^^ v[i + 8]!

/-! ## 3.3 Padding data and computing a BLAKE2 digest -/

/-- The `i`-th little-endian 64-bit word of a byte string (bytes 8i … 8i+7). -/
def word64At (b : List Byte) (i : Nat) : W := BitVec.ofNat 64 (leBytesToNum ((b.drop (8 * i)).take 8))

/-- The parameter block XORed into IV: digest length nn, key length kk, fanout 1, depth 1, then the
16-byte salt and the 16-byte personalization as little-endian words. -/
def init (kk nn : Nat) (salt personal : List Byte) : List W :=
  List.zipWith (· ^^^ ·) IV
    [0x01010000 ^^^ (BitVec.ofNat 64 kk <<< 8) ^^^ BitVec.ofNat 64 nn, 0, 0, 0,
     word64At salt 0, word64At salt 1, word64At personal 0, word64At personal 1]

/-- The 16 message words of a 128-byte block. -/
def words16 (b : List Byte) : List W := (List.range 16).map (word64At b)

/-- BLAKE2b with a key of kk ≤ 64 bytes (empty for unkeyed hashing), giving nn bytes (1 ≤ nn ≤ 64).
The key, padded to a full block, comes before the message; the data is padded with zeros to whole
blocks (at least one); every block but the last is compressed with the byte count so far, the last
with the total and the final flag. -/
def hash (key salt personal : List Byte) (nn : Nat) (msg : List Byte) : List Byte :=
  let kk := key.length
  let data := (if kk = 0 then [] else key ++ List.replicate (128 - kk) 0) ++ msg
  let dd := if data.length = 0 then 1 else (data.length + 127) / 128
  let d := blocks 128 (data ++ List.replicate (128 * dd - data.length) 0)
  let h := (List.range (dd - 1)).foldl (fun h i => F h (words16 d[i]!) (128 * (i + 1)) false)
    (init kk nn salt personal)
  let h := F h (words16 d[dd - 1]!) data.length true
  (h.flatMap u64ToLE).take nn

end Spec.Blake2b
