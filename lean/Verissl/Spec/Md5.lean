import Verissl.Spec.Bytes

/-!
# MD5 specification (RFC 1321)

A transcription of R. Rivest, *The MD5 Message-Digest Algorithm*, RFC 1321, April 1992, for
messages made of whole bytes. Section numbers refer to that document. Words are `BitVec 32`, so `+`
is addition modulo 2³², and they are read and written least significant byte first (section 2).

Section 3.4 lists the 64 steps as `[abcd k s i]`, naming the registers ABCD, DABC, CDAB, BCDA in
turn. `step` writes the same computation with one naming: it updates the first register and then
rotates the four, so the register the RFC's next step updates comes first.

MD5 is no longer collision resistant; it is specified here because OpenSSL still provides it.
-/

namespace Spec.Md5

/-! ## 3.4 Auxiliary functions and the table T -/

def F (x y z : Word) : Word := (x &&& y) ||| (~~~x &&& z)
def G (x y z : Word) : Word := (x &&& z) ||| (y &&& ~~~z)
def H (x y z : Word) : Word := x ^^^ y ^^^ z
def I (x y z : Word) : Word := y ^^^ (x ||| ~~~z)

/-- T[1] … T[64]: the integer part of 4294967296 · |sin(i)|, i in radians. -/
def T : List Word := [
  0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
  0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
  0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
  0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed, 0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
  0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
  0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
  0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
  0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391]

/-- The `k` of each of the 64 steps, as listed in rounds 1 to 4. -/
def k : List Nat := [
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
  1, 6, 11, 0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12,
  5, 8, 11, 14, 1, 4, 7, 10, 13, 0, 3, 6, 9, 12, 15, 2,
  0, 7, 14, 5, 12, 3, 10, 1, 8, 15, 6, 13, 4, 11, 2, 9]

/-- The `s` of each of the 64 steps. -/
def s : List Nat := [
  7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22, 7, 12, 17, 22,
  5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20, 5, 9, 14, 20,
  4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23, 4, 11, 16, 23,
  6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21, 6, 10, 15, 21]

/-- The auxiliary function of step `i` (0-based): F in round 1, G in round 2, H in 3, I in 4. -/
def aux (i : Nat) : Word → Word → Word → Word :=
  if i < 16 then F else if i < 32 then G else if i < 48 then H else I

/-! ## 3.3 Initial buffer -/

def A₀ : List Word := [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476]

/-! ## 3.1-3.2 Padding -/

/-- The message, a 1 bit and zeros up to 448 mod 512 bits (the byte `0x80` and zero bytes), then
the length in bits as 64 bits, low-order byte first. -/
def pad (M : List Byte) : List Byte :=
  M ++ [0x80] ++ List.replicate ((119 - M.length % 64) % 64) 0 ++ u64ToLE (BitVec.ofNat 64 (8 * M.length))

/-! ## 3.4 Processing a block -/

/-- Step `i` (0-based) on the registers: a = b + ((a + aux(b, c, d) + X[k] + T[i]) <<< s), then the
registers rotate so the next step's a comes first. -/
def step (X : List Word) (v : List Word) (i : Nat) : List Word :=
  let a := v[0]!; let b := v[1]!; let c := v[2]!; let d := v[3]!
  [d, b + (a + aux i b c d + X[k[i]!]! + T[i]!).rotateLeft s[i]!, b, c]

/-- One 16-word block X: the 64 steps, then each register added to its value before the block. -/
def compress (Hs : List Word) (block : List Byte) : List Word :=
  let X := (List.range 16).map (wordLEAt block)
  let v := (List.range 64).foldl (step X) Hs
  List.zipWith (· + ·) Hs v

/-! ## 3.5 Output -/

/-- MD5 of a byte message (the RFC takes the length modulo 2⁶⁴; here it must be below 2⁶⁴ bits). -/
def hash (M : List Byte) : List Byte :=
  ((blocks 64 (pad M)).foldl compress A₀).flatMap wordToLE

end Spec.Md5
