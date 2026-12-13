import Verissl.Proofs.Sha256
import Verissl.Proofs.Hmac
import Verissl.Proofs.Hkdf
import Verissl.Proofs.Chacha20
import Verissl.Proofs.Poly1305

/-!
# Main result

The Rust function `verissl::sha256::sha256`, as translated to Lean by Charon and Aeneas, never panics
and never loops forever on any input whose length in bits fits in 64 bits (the limit FIPS 180-4 sets),
and its output is exactly the SHA-256 digest defined in `Verissl.Spec.Sha256`. The same holds for
`verissl::hmac::hmac_sha256` against `Verissl.Spec.Hmac`, and for `verissl::hkdf::extract` and
`verissl::hkdf::expand` against `Verissl.Spec.Hkdf`, and for `verissl::chacha20::encrypt` against
`Verissl.Spec.Chacha20`, and for `verissl::poly1305::poly1305` against `Verissl.Spec.Poly1305`.
-/

open Aeneas Aeneas.Std Result

namespace verissl

unseal Result in
/-- A total-correctness spec means the computation returns `ok`: `Result` has no effect other than
failure, and failure has no weakest precondition. -/
theorem ok_of_spec {α} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ v, m = ok v ∧ p v :=
  Data.Coinductive.DWP.induction (θ := WP.effectWP) (m := m)
    (P := fun (t : Data.Coinductive.ITree RustEffect α) _ => ∃ v, t = Result.ok v ∧ p v)
    (fun v _ hv => ⟨v, rfl, hv⟩)
    (fun effect _ _ hwp => by
      rcases effect with ⟨e⟩
      exact hwp.elim)
    h

/-- **SHA-256 is correct.** For every byte slice `msg` with `8 · |msg| < 2⁶⁴`, the Rust `sha256`
returns successfully, and the 32 bytes it returns are `Spec.Sha256.hash` of the message. -/
theorem sha256_correct (msg : Slice U8) (h : 8 * msg.length < 2 ^ 64) :
    ∃ out, sha256.sha256 msg = ok out ∧
      out.val.map (·.bv) = Spec.Sha256.hash (msg.val.map (·.bv)) :=
  ok_of_spec (sha256.sha256_spec msg h)

/-- **HMAC-SHA256 is correct.** For every key and message, the Rust `hmac_sha256` returns
successfully with exactly `Spec.Hmac.hmac key msg`, provided both SHA-256 inputs stay within
the FIPS 180-4 length limit (the key, and the message plus one 64-byte block) and the inner input
(the message plus 64 bytes) fits in a `Vec` (at most `usize::MAX` bytes). -/
theorem hmac_sha256_correct (key msg : Slice U8) (hkey : 8 * key.length < 2 ^ 64)
    (hmsg : 8 * (msg.length + 64) < 2 ^ 64) (hvec : msg.length + 64 ≤ Usize.max) :
    ∃ out, hmac.hmac_sha256 key msg = ok out ∧
      out.val.map (·.bv) = Spec.Hmac.hmac (key.val.map (·.bv)) (msg.val.map (·.bv)) :=
  ok_of_spec (hmac.hmac_sha256_spec key msg hkey hmsg hvec)

/-- **HKDF-Extract is correct**, under the same conditions as HMAC (the salt is the HMAC key and
the input key material the message). -/
theorem hkdf_extract_correct (salt ikm : Slice U8) (hsalt : 8 * salt.length < 2 ^ 64)
    (hikm : 8 * (ikm.length + 64) < 2 ^ 64) (hvec : ikm.length + 64 ≤ Usize.max) :
    ∃ out, hkdf.extract salt ikm = ok out ∧
      out.val.map (·.bv) = Spec.Hkdf.extract (salt.val.map (·.bv)) (ikm.val.map (·.bv)) :=
  ok_of_spec (hkdf.extract_spec salt ikm hsalt hikm hvec)

/-- **HKDF-Expand is correct.** For every output length L ≤ 255 · 32 (the RFC's limit; the Rust
panics above it), `expand` returns exactly `Spec.Hkdf.expand prk info L`. Each HMAC input is at
most T(i-1) ‖ info ‖ i, so `info` is bounded as the HMAC message is, plus those 33 bytes. -/
theorem hkdf_expand_correct (prk info : Slice U8) (len : Usize) (hlen : len.val ≤ 255 * 32)
    (hprk : 8 * prk.length < 2 ^ 64)
    (hinfo : 8 * (info.length + 97) < 2 ^ 64) (hvec : info.length + 97 ≤ Usize.max) :
    ∃ out, hkdf.expand prk info len = ok out ∧
      out.val.map (·.bv) = Spec.Hkdf.expand (prk.val.map (·.bv)) (info.val.map (·.bv)) len.val :=
  ok_of_spec (hkdf.expand_spec prk info len hlen hprk hinfo hvec)

/-- **ChaCha20 is correct.** For every key, nonce, initial block counter and message (of any
length), the Rust `encrypt` returns exactly `Spec.Chacha20.encrypt`. Decryption is the same
function. -/
theorem chacha20_correct (key : Array U8 32#usize) (counter : U32) (nonce : Array U8 12#usize)
    (msg : Slice U8) :
    ∃ out, chacha20.encrypt key counter nonce msg = ok out ∧
      out.val.map (·.bv) = Spec.Chacha20.encrypt (key.val.map (·.bv)) counter.bv
        (nonce.val.map (·.bv)) (msg.val.map (·.bv)) :=
  ok_of_spec (chacha20.encrypt.spec key counter nonce msg)

/-- **Poly1305 is correct.** For every key and message (of any length), the Rust `poly1305`
returns exactly `Spec.Poly1305.mac msg key`: the arithmetic modulo 2¹³⁰ − 5 in 26-bit limbs never
overflows and always reduces to the spec's value. -/
theorem poly1305_correct (key : Array U8 32#usize) (msg : Slice U8) :
    ∃ out, poly1305.poly1305 key msg = ok out ∧
      out.val.map (·.bv) = Spec.Poly1305.mac (msg.val.map (·.bv)) (key.val.map (·.bv)) :=
  ok_of_spec (poly1305.poly1305.spec key msg)

end verissl
