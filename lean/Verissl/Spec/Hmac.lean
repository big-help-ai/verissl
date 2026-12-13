import Verissl.Spec.Sha256

/-!
# HMAC-SHA256 specification (FIPS 198-1, RFC 2104)

A direct transcription of FIPS PUB 198-1, *The Keyed-Hash Message Authentication Code (HMAC)*,
July 2008, section 4, with H = SHA-256 from `Verissl.Spec.Sha256`. Like that file, this is the
trusted statement of what HMAC-SHA256 is, independent of the Rust code and of Aeneas.
-/

namespace Spec.Hmac


/-- B, the input block size of SHA-256 in bytes. -/
def B : Nat := 64

/-- ipad and opad are these bytes repeated B times. -/
def ipad : Byte := 0x36
def opad : Byte := 0x5c

/-- Steps 1–3: K₀ is K if it is B bytes long; otherwise K, hashed first if it is longer than B,
followed by zero bytes up to B bytes. -/
def keyBlock (K : List Byte) : List Byte :=
  let K' := if K.length > B then Sha256.hash K else K
  K' ++ List.replicate (B - K'.length) 0

/-- Steps 4–9: HMAC(K, text) = H((K₀ ⊕ opad) ‖ H((K₀ ⊕ ipad) ‖ text)). -/
def hmac (K text : List Byte) : List Byte :=
  let K₀ := keyBlock K
  Sha256.hash (K₀.map (· ^^^ opad) ++ Sha256.hash (K₀.map (· ^^^ ipad) ++ text))

end Spec.Hmac
