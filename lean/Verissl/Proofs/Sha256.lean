import Verissl.Proofs.Md
open Aeneas Aeneas.Std Result

/-!
# SHA-256: whole messages

Builds on `Sha256Core`: the digest output, the block loader, the loop over full blocks, and the
padding of the last one or two blocks (FIPS 180-4 §5.1.1), giving `finish.spec` for any initial
value, then `sha256_spec` and `sha224_spec`, which relate the Rust `sha256` and `sha224` to
`Spec.Sha256.hash` and `Spec.Sha224.hash`.
-/

namespace verissl.sha256
open Spec Spec.Sha256
open verissl.md (blocks_take_succ)

@[simp] theorem wordToBE_length (w : Word) : (wordToBE w).length = 4 := rfl

/-- Byte `4i + b` of words serialized four bytes each (big- or little-endian). -/
theorem flatMap4_getElem! (f : Word → List Spec.Byte) (hf : ∀ w, (f w).length = 4)
    (ws : List Word) (i b : Nat) (hi : i < ws.length) (hb : b < 4) :
    (ws.flatMap f)[4 * i + b]! = (f ws[i]!)[b]! := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    simp only [List.flatMap_cons, getElem!_append', hf]
    cases i with
    | zero => simp [hb]
    | succ i =>
      simp only [show ¬ 4 * (i + 1) + b < 4 by omega, ite_false,
        show 4 * (i + 1) + b - 4 = 4 * i + b by omega, ih i (by simp at hi; omega)]
      simp

theorem flatMap_wordToBE_getElem! (ws : List Word) (i b : Nat) (hi : i < ws.length) (hb : b < 4) :
    (ws.flatMap wordToBE)[4 * i + b]! = (wordToBE ws[i]!)[b]! :=
  flatMap4_getElem! wordToBE wordToBE_length ws i b hi hb

theorem byte_of_shr (x : BitVec 32) :
    (x >>> 24).setWidth 8 = x.extractLsb' 24 8 ∧ (x >>> 16).setWidth 8 = x.extractLsb' 16 8 ∧
    (x >>> 8).setWidth 8 = x.extractLsb' 8 8 ∧ x.setWidth 8 = x.extractLsb' 0 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i hi; simp)

abbrev digestSpec (state : Array U32 8#usize) : List Spec.Byte := (words state).flatMap wordToBE

theorem digest_byte (state : Array U32 8#usize) (i b : Nat) (hi : i < 8) (hb : b < 4) :
    (digestSpec state)[4 * i + b]! = (wordToBE (state.val[i]!).bv)[b]! := by
  rw [digestSpec, flatMap_wordToBE_getElem! _ _ _ (by simp [words]; omega) hb,
    words_getElem! _ _ (by scalar_tac)]

theorem digest_bytes_loop.spec (state : Array U32 8#usize) (out : Array U8 32#usize) (i : Usize)
    (hi : i.val ≤ 8) (hinv : ∀ k < 4 * i.val, (out.val[k]!).bv = (digestSpec state)[k]!) :
    digest_bytes_loop state out i ⦃ r => ∀ k < 32, (r.val[k]!).bv = (digestSpec state)[k]! ⦄ := by
  unfold digest_bytes_loop
  split
  · step*
    intro k hk
    by_cases hlt : k < 4 * i.val
    · have := hinv k hlt
      simp_lists [*] at this ⊢
      exact this
    · obtain ⟨b, rfl, hb⟩ : ∃ b, k = 4 * i.val + b ∧ b < 4 := ⟨k - 4 * i.val, by omega, by scalar_tac⟩
      rw [digest_byte _ _ _ (by scalar_tac) hb]
      subst_vars
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl | rfl
      all_goals
        simp_lists [*]
        simp only [wordToBE, UScalar.cast_bv_eq, *]
        simp
        simp [(byte_of_shr _).1, (byte_of_shr _).2.1, (byte_of_shr _).2.2.1, (byte_of_shr _).2.2.2]
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 8 - i.val
decreasing_by scalar_decr_tac


theorem flatMap4_length (f : Word → List Spec.Byte) (hf : ∀ w, (f w).length = 4) (l : List Word) :
    (l.flatMap f).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons w l ih => simp [List.flatMap_cons, ih, hf]; ring

@[simp] theorem flatMap_wordToBE_length (l : List Word) : (l.flatMap wordToBE).length = 4 * l.length :=
  flatMap4_length wordToBE wordToBE_length l

@[step] theorem digest_bytes.spec (state : Array U32 8#usize) :
    digest_bytes state ⦃ r => bytes r = digestSpec state ⦄ := by
  unfold digest_bytes
  step with digest_bytes_loop.spec as ⟨ r, hr ⟩
  apply list_ext_getElem! (n := 32) (by simp [bytes])
    (by simp only [digestSpec, flatMap_wordToBE_length, words, List.length_map]; simp)
  intro k hk
  rw [← hr k hk]
  simp [bytes, List.getElem?_eq_getElem (show k < r.val.length by simp; omega)]

theorem absorb_loop.spec (I : List Word) (msg : Slice U8) (state : Array U32 8#usize) (off : Usize)
    (hoff : off.val ≤ msg.length) (h64 : off.val % 64 = 0)
    (hst : words state = (blocks 64 ((msgBytes msg).take off.val)).foldl Spec.Sha256.compress I) :
    absorb_loop msg state off ⦃ st off' => off'.val = 64 * (msg.length / 64) ∧
      words st = (blocks 64 ((msgBytes msg).take off'.val)).foldl Spec.Sha256.compress I ⦄ := by
  unfold absorb_loop
  simp only [step_simps]
  let* ⟨ i1, i1_post, i1_post1 ⟩ ← Usize.sub_spec
  spec_split
  · let* ⟨ block, block_post ⟩ ← md.load_block.spec
    let* ⟨ state1, state1_post ⟩ ← compress.spec
    let* ⟨ off1, off1_post ⟩ ← Usize.add_spec
    step with absorb_loop.spec I
    rw [off1_post, blocks_take_succ _ _ h64 (by simp [msgBytes]; scalar_tac), List.foldl_append,
      ← hst, ← block_post, state1_post]
    · rfl
    · exact ⟨st_post, st_post1⟩
  · simp only [step_simps]
    agrind
termination_by msg.length - off.val
decreasing_by scalar_decr_tac


@[step] theorem absorb.spec (iv : Array U32 8#usize) (msg : Slice U8) :
    absorb iv msg ⦃ st off => off.val = 64 * (msg.length / 64) ∧
      words st = (blocks 64 ((msgBytes msg).take off.val)).foldl Spec.Sha256.compress (words iv) ⦄ := by
  unfold absorb
  step with absorb_loop.spec (words iv) as ⟨ st, off, h1, h2 ⟩
  · simp [blocks]
  · exact ⟨h1, h2⟩

/-- The Rust `finish` computes the final hash state of the padded message from any initial value. -/
@[step] theorem finish.spec (iv : Array U32 8#usize) (msg : Slice U8) (hlen : 8 * msg.length < 2 ^ 64) :
    finish iv msg ⦃ r => words r = (blocks 64 (pad (msgBytes msg))).foldl Spec.Sha256.compress (words iv) ⦄ := by
  unfold finish
  step with absorb.spec as ⟨ st, off, hoff, hst ⟩
  step with md.be_bit_len.spec as ⟨ L, hL ⟩
  step with md.tail.spec as ⟨ last, extra, two, ht ⟩
  have hpad : Spec.Sha256.pad (msgBytes msg) = md.padded (msgBytes msg) (bytes L) := by
    rw [hL, md.padded, Spec.Sha256.pad]
    simp
  step*
  all_goals
    rw [hpad, ht, List.foldl_append, ← hst]
    simp [*]

theorem sha256_spec (msg : Slice U8) (hlen : 8 * msg.length < 2 ^ 64) :
    sha256 msg ⦃ r => bytes r = Spec.Sha256.hash (msgBytes msg) ⦄ := by
  unfold sha256
  step*
  rw [r_post, digestSpec, a_post, H0_words]
  rfl

theorem H0_224_words : words H0_224 = Spec.Sha224.H₀ := by
  unfold H0_224; rfl

theorem sha224_loop.spec (full : Array U8 32#usize) (out : Array U8 28#usize) (i : Usize)
    (hi : i.val ≤ 28) (hinv : ∀ k < i.val, out.val[k]! = full.val[k]!) :
    sha224_loop full out i ⦃ r => ∀ k < 28, r.val[k]! = full.val[k]! ⦄ := by
  unfold sha224_loop
  split
  · step*
    intro k hk
    subst a_post
    by_cases hki : k = i.val
    · subst hki
      simp_lists [*]
    · have := hinv k (by scalar_tac)
      simp_lists at this ⊢
      exact this
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 28 - i.val
decreasing_by scalar_decr_tac

theorem sha224_spec (msg : Slice U8) (hlen : 8 * msg.length < 2 ^ 64) :
    sha224 msg ⦃ r => bytes r = Spec.Sha224.hash (msgBytes msg) ⦄ := by
  unfold sha224
  step*
  step with sha224_loop.spec as ⟨ r, hr ⟩
  have hlen' : ((List.foldl Sha256.compress (words H0_224) (blocks 64 (pad (msgBytes msg)))).flatMap
      wordToBE).length = 32 := by rw [← a_post, ← digestSpec, ← full_post]; simp [bytes]
  apply list_ext_getElem! (n := 28) (by simp [bytes])
    (by rw [Spec.Sha224.hash, ← H0_224_words, List.length_take, hlen']; rfl)
  intro k hk
  rw [bytes_getElem! _ _ (by simpa using hk), hr k hk, ← bytes_getElem! _ _ (by simp; omega), full_post,
    digestSpec, a_post, Spec.Sha224.hash, ← H0_224_words]
  simp [List.getElem!_eq_getElem?_getD, hk]

end verissl.sha256
