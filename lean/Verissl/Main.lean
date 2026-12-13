import Verissl.Proofs.Sha256

/-!
# Main result

The Rust function `verissl::sha256::sha256`, as translated to Lean by Charon and Aeneas, never panics
and never loops forever on any input whose length in bits fits in 64 bits (the limit FIPS 180-4 sets),
and its output is exactly the SHA-256 digest defined in `Verissl.Spec.Sha256`.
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

end verissl
