import Verissl.Proofs.Sha256
import Verissl.Spec.Hmac
open Aeneas Aeneas.Std Result

/-!
# HMAC-SHA256

Proofs that the Aeneas translation of `src/hmac.rs` computes `Spec.Hmac.hmac`. The two hash calls
are discharged by `sha256.sha256_spec`, so this file only has to show that the Rust code builds
the right key block and the right inputs for them.
-/

namespace verissl.hmac
open Spec
open verissl.sha256 (bytes msgBytes list_ext_getElem! getElem!_append')

/-! ## K₀ -/

theorem zeros_u8 (k : Nat) (hk : k < 64) : (Array.repeat 64#usize 0#u8).val[k]! = 0#u8 := by
  rw [Array.repeat_val, getElem!_pos _ _ (by simp; omega), List.getElem_replicate]

@[simp, scalar_tac_simps] theorem B_val : B.val = 64 := by simp [B]

theorem key_block_loop0.spec (k0 : Array U8 64#usize) (d : Array U8 32#usize) (i : Usize)
    (hi : i.val ≤ 32)
    (hinv : ∀ k < 64, k0.val[k]! = if k < i.val then d.val[k]! else 0#u8) :
    key_block_loop0 k0 d i ⦃ r => ∀ k < 64, r.val[k]! = if k < 32 then d.val[k]! else 0#u8 ⦄ := by
  unfold key_block_loop0
  split
  · step*
    intro k hk
    subst_vars
    by_cases hki : k = i.val
    · subst hki; simp_lists [*]; simp
    · have := hinv k hk
      simp_lists [hki] at this ⊢
      rw [this]
      split_ifs <;> first | rfl | omega
  · simp only [WP.spec_ok]
    intro k hk
    rw [hinv k hk]
    split_ifs <;> first | rfl | scalar_tac
termination_by 32 - i.val
decreasing_by scalar_decr_tac

theorem key_block_loop1.spec (key : Slice U8) (k0 : Array U8 64#usize) (i : Usize)
    (hlen : key.length ≤ 64) (hi : i.val ≤ key.length)
    (hinv : ∀ k < 64, k0.val[k]! = if k < i.val then key.val[k]! else 0#u8) :
    key_block_loop1 key k0 i ⦃ r =>
      ∀ k < 64, r.val[k]! = if k < key.length then key.val[k]! else 0#u8 ⦄ := by
  unfold key_block_loop1
  dsimp only
  split
  · step*
    intro k hk
    subst_vars
    by_cases hki : k = i.val
    · subst hki; simp_lists [*]; simp
    · have := hinv k hk
      simp_lists [hki] at this ⊢
      rw [this]
      split_ifs <;> first | rfl | omega
  · simp only [WP.spec_ok]
    intro k hk
    rw [hinv k hk]
    split_ifs <;> first | rfl | scalar_tac
termination_by key.length - i.val
decreasing_by scalar_decr_tac

/-- An array that is `src` followed by zeros is `src ++ replicate`, as the spec writes K₀. -/
theorem bytes_of_prefix (r : Array U8 64#usize) (src : List U8) (hsrc : src.length ≤ 64)
    (h : ∀ k < 64, r.val[k]! = if k < src.length then src[k]! else 0#u8) :
    bytes r = src.map (·.bv) ++ List.replicate (Hmac.B - src.length) 0 := by
  apply list_ext_getElem! (n := 64) (by simp [bytes]) (by simp [Hmac.B]; omega)
  intro k hk
  have hr : k < r.val.length := by simp; omega
  rw [getElem!_append']
  simp only [bytes, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hr,
    Option.map_some, Option.getD_some, List.length_map]
  have := h k hk
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some] at this
  rw [this]
  split
  · rename_i hk'
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk']
  · rename_i hk'
    simp [Hmac.B, show k - src.length < 64 - src.length by omega]

@[step] theorem key_block.spec (key : Slice U8) (hkey : 8 * key.length < 2 ^ 64) :
    key_block key ⦃ r => bytes r = Hmac.keyBlock (msgBytes key) ⦄ := by
  unfold key_block
  dsimp only
  split
  · step with sha256.sha256_spec key hkey as ⟨ d, hd ⟩
    step with key_block_loop0.spec as ⟨ r, hr ⟩
    · intro k hk; rw [zeros_u8 k hk]; simp
    have hdlen : d.val.length = 32 := by simp
    rw [bytes_of_prefix r d.val (by omega) (by simpa [hdlen] using hr)]
    have hgt : (msgBytes key).length > Hmac.B := by simp [Hmac.B, Slice.length] at *; scalar_tac
    simp only [Hmac.keyBlock, hgt, ↓reduceIte]; rw [← hd]
    simp [bytes]
  · step with key_block_loop1.spec as ⟨ r, hr ⟩
    · intro k hk; rw [zeros_u8 k hk]; simp
    have hle : ¬ (msgBytes key).length > Hmac.B := by simp [Hmac.B, Slice.length] at *; scalar_tac
    rw [bytes_of_prefix r key.val (by simp [Slice.length] at *; scalar_tac) (by simpa [Slice.length] using hr)]
    simp only [Hmac.keyBlock, hle, ↓reduceIte]
    simp [msgBytes]

/-! ## (K₀ ⊕ pad) ‖ text -/

theorem take_succ {α} [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]!] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem h]
  rfl

theorem padded_concat_loop0.spec (k0 : Array U8 64#usize) (pad : U8) (v : alloc.vec.Vec U8)
    (i : Usize) (hi : i.val ≤ 64) (hv : v.val = (k0.val.take i.val).map (· ^^^ pad)) :
    padded_concat_loop0 k0 pad v i ⦃ r => r.val = k0.val.map (· ^^^ pad) ⦄ := by
  unfold padded_concat_loop0
  split
  · step*
    · simp [hv]; scalar_tac
    · simp_all [take_succ k0.val i.val (by simp; scalar_tac)]
      apply UScalar.eq_of_val_eq
      rw [List.getElem?_eq_getElem (by simp; scalar_tac)]
      simp [i2_post]
  · simp only [WP.spec_ok]
    rw [hv, List.take_of_length_le (by simp; scalar_tac)]
termination_by 64 - i.val
decreasing_by scalar_decr_tac

theorem padded_concat_loop1.spec (msg : Slice U8) (v : alloc.vec.Vec U8) (j : Usize)
    (pre : List U8) (hpre : pre.length + msg.length ≤ Usize.max)
    (hj : j.val ≤ msg.length) (hv : v.val = pre ++ msg.val.take j.val) :
    padded_concat_loop1 msg v j ⦃ r => r.val = pre ++ msg.val ⦄ := by
  unfold padded_concat_loop1
  dsimp only
  split
  · step*
    · simp [hv, Slice.length] at *; scalar_tac
    · simp_all [take_succ msg.val j.val (by simp [Slice.length] at *; scalar_tac)]
  · simp only [WP.spec_ok]
    rw [hv, List.take_of_length_le (by simp [Slice.length] at *; scalar_tac)]
termination_by msg.length - j.val
decreasing_by scalar_decr_tac

@[step] theorem padded_concat.spec (k0 : Array U8 64#usize) (pad : U8) (msg : Slice U8)
    (hlen : msg.length + 64 ≤ Usize.max) :
    padded_concat k0 pad msg ⦃ r => r.val = k0.val.map (· ^^^ pad) ++ msg.val ⦄ := by
  unfold padded_concat
  step with padded_concat_loop0.spec as ⟨ v, hv ⟩
  all_goals try simp
  step with padded_concat_loop1.spec (pre := k0.val.map (· ^^^ pad)) as ⟨ r, hr ⟩
  all_goals first | exact hr | simp [hv]

theorem bytes_xor (k0 : Array U8 64#usize) (pad : U8) :
    (k0.val.map (· ^^^ pad)).map (·.bv) = (bytes k0).map (· ^^^ pad.bv) := by
  simp [bytes, Function.comp_def, UScalar.bv_xor]

/-! ## HMAC -/

theorem hmac_sha256_spec (key msg : Slice U8) (hkey : 8 * key.length < 2 ^ 64)
    (hmsg : 8 * (msg.length + 64) < 2 ^ 64) (hvec : msg.length + 64 ≤ Usize.max) :
    hmac_sha256 key msg ⦃ r => bytes r = Hmac.hmac (msgBytes key) (msgBytes msg) ⦄ := by
  unfold hmac_sha256
  simp only [lift]
  step with key_block.spec key hkey as ⟨ k0, hk0 ⟩
  step with padded_concat.spec k0 54#u8 msg hvec as ⟨ inner_in, hin ⟩
  have hs : (alloc.vec.Vec.deref inner_in).val = inner_in.val := by simp [alloc.vec.Vec.deref]
  step with sha256.sha256_spec (alloc.vec.Vec.deref inner_in)
    (by simp [Slice.length, hs, hin] at *; omega) as ⟨ inner, hinner ⟩
  have hs1 : (Array.to_slice inner).val = inner.val := by simp [Array.to_slice]
  step with padded_concat.spec k0 92#u8 (Array.to_slice inner)
    (by simp [Slice.length, hs1]; scalar_tac) as ⟨ outer_in, hout ⟩
  have hs2 : (alloc.vec.Vec.deref outer_in).val = outer_in.val := by simp [alloc.vec.Vec.deref]
  step with sha256.sha256_spec (alloc.vec.Vec.deref outer_in)
    (by simp [Slice.length, hs2, hout]) as ⟨ out, hout' ⟩
  have hipad : ∀ x : U8, (x ^^^ 54#u8).bv = x.bv ^^^ Hmac.ipad := fun x => by rw [UScalar.bv_xor]; rfl
  have hopad : ∀ x : U8, (x ^^^ 92#u8).bv = x.bv ^^^ Hmac.opad := fun x => by rw [UScalar.bv_xor]; rfl
  have hi : msgBytes (alloc.vec.Vec.deref inner_in) =
      (bytes k0).map (· ^^^ Hmac.ipad) ++ msgBytes msg := by
    simp only [msgBytes, hs, hin, List.map_append, List.map_map, Function.comp_def, hipad, bytes]
  have ho : msgBytes (alloc.vec.Vec.deref outer_in) =
      (bytes k0).map (· ^^^ Hmac.opad) ++ bytes inner := by
    simp only [msgBytes, hs2, hout, hs1, List.map_append, List.map_map, Function.comp_def, hopad, bytes]
  rw [hout', ho, hinner, hi, Hmac.hmac, hk0]

end verissl.hmac
