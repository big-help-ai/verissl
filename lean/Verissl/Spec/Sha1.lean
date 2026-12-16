import Verissl.Spec.Sha256

/-!
# SHA-1 specification (FIPS 180-4)

A direct transcription of FIPS PUB 180-4, *Secure Hash Standard*, August 2015, for SHA-1 on messages
made of whole bytes. Section numbers refer to that document. SHA-1 pads messages exactly as SHA-256
does (5.1.1), and its Ch and Maj functions are the ones defined for SHA-256 (4.1.1 and 4.1.2 give
the same formulas), so this file uses `Spec.Sha256.pad`, `Ch` and `Maj`.

SHA-1 is no longer collision resistant; it is specified here because OpenSSL still provides it.
-/

namespace Spec.Sha1

def ROTL (n : Nat) (x : Word) : Word := x.rotateLeft n

/-! ## 4.1.1 Functions -/

def Parity (x y z : Word) : Word := x ^^^ y ^^^ z

def f (t : Nat) (x y z : Word) : Word :=
  if t ≤ 19 then Sha256.Ch x y z
  else if t ≤ 39 then Parity x y z
  else if t ≤ 59 then Sha256.Maj x y z
  else Parity x y z

/-! ## 4.2.1 Constants -/

def K (t : Nat) : Word :=
  if t ≤ 19 then 0x5a827999
  else if t ≤ 39 then 0x6ed9eba1
  else if t ≤ 59 then 0x8f1bbcdc
  else 0xca62c1d6

/-! ## 5.3.1 Initial hash value -/

def H₀ : List Word := [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]

/-! ## 6.1.2 Hash computation -/

/-- Step 1: the message schedule W₀ … W₇₉ of one 512-bit block. -/
def schedule (block : List Byte) : List Word :=
  (List.range 80).foldl (init := []) fun W t =>
    W ++ [if t < 16 then wordBEAt block t
          else ROTL 1 (W[t - 3]! ^^^ W[t - 8]! ^^^ W[t - 14]! ^^^ W[t - 16]!)]

/-- Step 3: round t on the working variables a, b, c, d, e. -/
def round (v : List Word) (t : Nat) (Wt : Word) : List Word :=
  match v with
  | [a, b, c, d, e] =>
    let T := ROTL 5 a + f t b c d + e + K t + Wt
    [T, a, ROTL 30 b, c, d]
  | _ => v

/-- Steps 1–4 for one block: the next intermediate hash value H⁽ⁱ⁾ from H⁽ⁱ⁻¹⁾. -/
def compress (H : List Word) (block : List Byte) : List Word :=
  let W := schedule block
  let v := (List.range 80).foldl (fun v t => round v t W[t]!) H  -- step 2 sets v := H
  List.zipWith (· + ·) H v                                        -- step 4

/-- SHA-1 of a byte message (FIPS 180-4 requires its length in bits to be below 2⁶⁴). -/
def hash (M : List Byte) : List Byte :=
  ((blocks 64 (Sha256.pad M)).foldl compress H₀).flatMap wordToBE

end Spec.Sha1
