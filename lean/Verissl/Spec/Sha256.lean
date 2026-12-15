import Verissl.Spec.Bytes

/-!
# SHA-256 and SHA-224 specification (FIPS 180-4)

A direct transcription of FIPS PUB 180-4, *Secure Hash Standard*, August 2015, for SHA-256 and
SHA-224 on messages made of whole bytes. Section numbers refer to that document. Words are `BitVec 32`, so
`+` is addition modulo 2³² as the standard requires.

This file is the trusted statement of what SHA-256 and SHA-224 are. It is written for reading against the
standard, not for speed, and is independent of the Rust code and of Aeneas.
-/

namespace Spec.Sha256

/-! ## 4.1.2 Functions

Σ₀, Σ₁, σ₀ and σ₁ are spelled `BSIG0`, `BSIG1`, `SSIG0` and `SSIG1` as in RFC 6234, since `Σ` is
reserved syntax in Lean. -/

def ROTR (n : Nat) (x : Word) : Word := x.rotateRight n
def SHR (n : Nat) (x : Word) : Word := x >>> n

def Ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)
def Maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def BSIG0 (x : Word) : Word := ROTR 2 x ^^^ ROTR 13 x ^^^ ROTR 22 x
def BSIG1 (x : Word) : Word := ROTR 6 x ^^^ ROTR 11 x ^^^ ROTR 25 x
def SSIG0 (x : Word) : Word := ROTR 7 x ^^^ ROTR 18 x ^^^ SHR 3 x
def SSIG1 (x : Word) : Word := ROTR 17 x ^^^ ROTR 19 x ^^^ SHR 10 x

/-! ## 4.2.2 Constants -/

def K : List Word := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-! ## 5.3.3 Initial hash value -/

def H₀ : List Word :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-! ## 5.1.1 Padding

For a message of ℓ bits, append the bit 1, then k zero bits with ℓ + 1 + k ≡ 448 (mod 512), then ℓ
as a 64-bit big-endian integer. For a whole-byte message the bit 1 and the next seven zero bits make
the byte `0x80`, and the remaining zero bits are `(119 - ℓ/8 mod 64) mod 64` zero bytes. -/

def pad (M : List Byte) : List Byte :=
  M ++ [0x80] ++ List.replicate ((119 - M.length % 64) % 64) 0 ++ u64ToBE (BitVec.ofNat 64 (8 * M.length))

/-! ## 6.2.2 Hash computation -/

/-- Step 1: the message schedule W₀ … W₆₃ of one 512-bit block. -/
def schedule (block : List Byte) : List Word :=
  (List.range 64).foldl (init := []) fun W t =>
    W ++ [if t < 16 then wordBEAt block t
          else SSIG1 W[t - 2]! + W[t - 7]! + SSIG0 W[t - 15]! + W[t - 16]!]

/-- Step 3: one round on the working variables a, b, c, d, e, f, g, h. -/
def round (v : List Word) (Kt Wt : Word) : List Word :=
  match v with
  | [a, b, c, d, e, f, g, h] =>
    let T₁ := h + BSIG1 e + Ch e f g + Kt + Wt
    let T₂ := BSIG0 a + Maj a b c
    [T₁ + T₂, a, b, c, d + T₁, e, f, g]
  | _ => v

/-- Steps 1–4 for one block: the next intermediate hash value H⁽ⁱ⁾ from H⁽ⁱ⁻¹⁾. -/
def compress (H : List Word) (block : List Byte) : List Word :=
  let W := schedule block
  let v := (List.range 64).foldl (fun v t => round v K[t]! W[t]!) H  -- step 2 sets v := H
  List.zipWith (· + ·) H v                                             -- step 4

/-- SHA-256 of a byte message (FIPS 180-4 requires its length in bits to be below 2⁶⁴). -/
def hash (M : List Byte) : List Byte :=
  ((blocks 64 (pad M)).foldl compress H₀).flatMap wordToBE

end Spec.Sha256

/-! ## SHA-224 (5.3.2 and 6.3)

SHA-224 is SHA-256's computation (padding, schedule, compression) started from a different initial
hash value, with the digest truncated to its leftmost 224 bits, that is the first 28 bytes. -/

namespace Spec.Sha224

/-- 5.3.2 Initial hash value. -/
def H₀ : List Word :=
  [0xc1059ed8, 0x367cd507, 0x3070dd17, 0xf70e5939, 0xffc00b31, 0x68581511, 0x64f98fa7, 0xbefa4fa4]

/-- SHA-224 of a byte message (FIPS 180-4 requires its length in bits to be below 2⁶⁴). -/
def hash (M : List Byte) : List Byte :=
  (((blocks 64 (Sha256.pad M)).foldl Sha256.compress H₀).flatMap wordToBE).take 28

end Spec.Sha224
