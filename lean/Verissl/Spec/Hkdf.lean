import Verissl.Spec.Hmac

/-!
# HKDF-SHA256 specification (RFC 5869)

A direct transcription of RFC 5869, *HMAC-based Extract-and-Expand Key Derivation Function*, May
2010, section 2, with HMAC-Hash = HMAC-SHA256 from `Verissl.Spec.Hmac`. Like the other specs, this
is trusted and independent of the Rust code and of Aeneas.
-/

namespace Spec.Hkdf

/-- HashLen, the output length of SHA-256 in bytes. -/
def HashLen : Nat := 32

/-- 2.2: PRK = HMAC-Hash(salt, IKM). A missing salt is a string of HashLen zeros, which HMAC
treats exactly like the empty salt, so callers pass `[]`. -/
def extract (salt IKM : List Byte) : List Byte := Hmac.hmac salt IKM

/-- 2.3: T(0) is empty, and T(i) = HMAC-Hash(PRK, T(i-1) ‖ info ‖ i) with i as one byte. -/
def T (PRK info : List Byte) : Nat → List Byte
  | 0 => []
  | i + 1 => Hmac.hmac PRK (T PRK info i ++ info ++ [BitVec.ofNat 8 (i + 1)])

/-- 2.3: with N = ⌈L / HashLen⌉, OKM is the first L bytes of T(1) ‖ T(2) ‖ … ‖ T(N). The RFC
requires L ≤ 255 · HashLen. -/
def expand (PRK info : List Byte) (L : Nat) : List Byte :=
  let N := (L + HashLen - 1) / HashLen
  ((List.range N).flatMap fun i => T PRK info (i + 1)).take L

end Spec.Hkdf
