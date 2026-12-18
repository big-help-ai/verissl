import Verissl.Proofs.Sha1
import Verissl.Proofs.Chacha20Block
import Verissl.Spec.Md5
open Aeneas Aeneas.Std Result

/-!
# MD5

Proofs that the Aeneas translation of `src/md5.rs` computes `Spec.Md5.hash`, ending in `md5_spec`.
The block function follows the SHA-1 proof (the steps as a fold, then the word-wise sum); message
words are read with ChaCha20's proven `le_word`, and the padding comes from `Proofs/Md.lean` with
the length written little-endian.
-/

namespace verissl.md5
open Spec Spec.Md5
open verissl.sha256 (words bytes msgBytes list_ext_getElem! words_getElem! wadd_bv flatMap4_getElem!
  flatMap4_length byte_of_shr)
open verissl.sha1 (rotl_bv)
open verissl.chacha20 (wordToLE_length)

theorem T_words : words T = Spec.Md5.T := by unfold T; rfl
theorem S_vals : S.val.map (·.val) = Spec.Md5.s := by unfold S; rfl
theorem K_vals : K.val.map (·.val) = Spec.Md5.k := by unfold K; rfl
theorem k_lt (i : Nat) (hi : i < 64) : Spec.Md5.k[i]! < 16 := by
  have : ∀ j : Fin 64, Spec.Md5.k[j.val]! < 16 := by decide
  exact this ⟨i, hi⟩

theorem map_getElem! {α β} [Inhabited α] [Inhabited β] (f : α → β) (l : List α) (i : Nat)
    (hi : i < l.length) : (l.map f)[i]! = f l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi]

@[step] theorem aux.spec (i : Usize) (x y z : U32) :
    aux i x y z ⦃ r => r.bv = Spec.Md5.aux i.val x.bv y.bv z.bv ⦄ := by
  unfold aux
  split
  · step*; simp [Spec.Md5.aux, F, show i.val < 16 by scalar_tac, *]
  · split
    · step*; simp [Spec.Md5.aux, G, show ¬ i.val < 16 by scalar_tac, show i.val < 32 by scalar_tac, *]
    · split
      · step*
        simp [Spec.Md5.aux, H, show ¬ i.val < 16 by scalar_tac, show ¬ i.val < 32 by scalar_tac,
          show i.val < 48 by scalar_tac, *]
      · step*
        simp [Spec.Md5.aux, I, show ¬ i.val < 16 by scalar_tac, show ¬ i.val < 32 by scalar_tac,
          show ¬ i.val < 48 by scalar_tac, *]

theorem List.four {α} (l : List α) (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

@[step] theorem step.spec (X : List Word) (v : Array U32 4#usize) (i : Usize) (x : U32)
    (hi : i.val < 64) (hx : x.bv = X[Spec.Md5.k[i.val]!]!) :
    step v i x ⦃ r => words r = Spec.Md5.step X (words v) i.val ⦄ := by
  obtain ⟨a, b, c, d, hs⟩ := List.four v.val (by simp)
  have hw : words v = [a.bv, b.bv, c.bv, d.bv] := by simp [words, hs]
  have hT : (T.val[i.val]!).bv = Spec.Md5.T[i.val]! := by
    rw [← T_words, words_getElem! _ _ (by scalar_tac)]
  have hS : (S.val[i.val]!).val = Spec.Md5.s[i.val]! := by
    rw [← S_vals, map_getElem! _ _ _ (by simp; scalar_tac)]
  rw [hw]
  unfold step
  step*
  simp only [hs, List.getElem_cons_succ, List.getElem_cons_zero] at *
  simp_lists at *
  simp only [words, Array.make_val, List.map_cons, List.map_nil, Spec.Md5.step, wadd_bv, rotl_bv,
    List.getElem!_cons_zero, List.getElem!_cons_succ, *]

/-- The block's 16 little-endian words, as the spec reads them. -/
abbrev Xs (block : Array U8 64#usize) : List Word := (List.range 16).map (wordLEAt (bytes block))

/-- `rounds X i v` runs steps `i … 63` on the registers `v`. -/
def rounds (X : List Word) (i : Nat) (v : List Word) : List Word :=
  (List.range' i (64 - i)).foldl (Spec.Md5.step X) v

theorem rounds_succ (X : List Word) (i : Nat) (hi : i < 64) (v : List Word) :
    rounds X i v = rounds X (i + 1) (Spec.Md5.step X v i) := by
  unfold rounds
  rw [show 64 - i = (64 - (i + 1)) + 1 by omega, List.range'_succ]
  rfl

theorem compress_loop0.spec (block : Array U8 64#usize) (v : Array U32 4#usize) (i : Usize)
    (hi : i.val ≤ 64) :
    compress_loop0 block v i ⦃ r => words r = rounds (Xs block) i.val (words v) ⦄ := by
  unfold compress_loop0
  split
  · have hk := k_lt i.val (by scalar_tac)
    have hK : (K.val[i.val]!).val = Spec.Md5.k[i.val]! := by
      rw [← K_vals, map_getElem! _ _ _ (by simp; scalar_tac)]
    let* ⟨ s, s_post ⟩ ← Array.to_slice.step_spec
    let* ⟨ i1, i1_post ⟩ ← Array.index_usize_spec
    have hi1 : i1.val = Spec.Md5.k[i.val]! := by rw [← hK, i1_post]; simp_lists
    let* ⟨ i2, i2_post ⟩ ← chacha20.le_word.spec
    let* ⟨ v1, v1_post ⟩ ← step.spec (Xs block)
    · rw [i2_post, s_post, chacha20.to_slice_msgBytes, ← hi1]
      simp [Xs, show i1.val < 16 by omega]
    let* ⟨ i3, i3_post ⟩ ← Usize.add_spec
    step with compress_loop0.spec as ⟨ r, hr ⟩
    rw [hr, rounds_succ _ i.val (by scalar_tac) (words v), ← v1_post, i3_post]
  · step*
    rw [show i.val = 64 by scalar_tac]
    rfl
termination_by 64 - i.val
decreasing_by scalar_decr_tac

theorem compress_loop1.spec (state s out : Array U32 4#usize) (j : Usize) (hj : j.val ≤ 4)
    (hinv : ∀ k < j.val, (out.val[k]!).bv = (state.val[k]!).bv + (s.val[k]!).bv) :
    compress_loop1 state s out j ⦃ r =>
      ∀ k < 4, (r.val[k]!).bv = (state.val[k]!).bv + (s.val[k]!).bv ⦄ := by
  unfold compress_loop1
  split
  · step*
    intro k hk
    subst a_post
    by_cases hkj : k = j.val
    · subst hkj
      simp_lists [*]
      rfl
    · have := hinv k (by scalar_tac)
      simp_lists at this ⊢
      exact this
  · step*
termination_by 4 - j.val
decreasing_by scalar_decr_tac

@[step] theorem compress.spec (state : Array U32 4#usize) (block : Array U8 64#usize) :
    compress state block ⦃ r => words r = Spec.Md5.compress (words state) (bytes block) ⦄ := by
  unfold compress
  step with compress_loop0.spec as ⟨ v, hv ⟩
  step with compress_loop1.spec as ⟨ r, hr ⟩
  have hv' : (List.range 64).foldl (Spec.Md5.step (Xs block)) (words state) = words v := by
    rw [hv, rounds, List.range_eq_range']
  simp only [Spec.Md5.compress]
  rw [hv']
  apply list_ext_getElem! (n := 4) (by simp [words]) (by simp [words])
  intro k hk
  rw [words_getElem! _ _ (by scalar_tac), hr k hk]
  simp [words, hk]

/-! ### Whole messages -/

theorem H0_words : words H0 = Spec.Md5.A₀ := by
  unfold H0; rfl

theorem absorb_loop.spec (msg : Slice U8) (state : Array U32 4#usize) (off : Usize)
    (hoff : off.val ≤ msg.length) (h64 : off.val % 64 = 0)
    (hst : words state = (blocks 64 ((msgBytes msg).take off.val)).foldl Spec.Md5.compress A₀) :
    absorb_loop msg state off ⦃ st off' => off'.val = 64 * (msg.length / 64) ∧
      words st = (blocks 64 ((msgBytes msg).take off'.val)).foldl Spec.Md5.compress A₀ ⦄ := by
  unfold absorb_loop
  step*
  rw [off1_post, md.blocks_take_succ _ _ h64 (by simp [msgBytes]; scalar_tac), List.foldl_append,
    ← hst, ← block_post, state1_post]
  rfl
termination_by msg.length - off.val
decreasing_by scalar_decr_tac

@[step] theorem absorb.spec (msg : Slice U8) :
    absorb msg ⦃ st off => off.val = 64 * (msg.length / 64) ∧
      words st = (blocks 64 ((msgBytes msg).take off.val)).foldl Spec.Md5.compress A₀ ⦄ := by
  unfold absorb
  step with absorb_loop.spec as ⟨ st, off, h1, h2 ⟩
  · simp [H0_words, blocks]
  · exact ⟨h1, h2⟩

abbrev digestSpec (state : Array U32 4#usize) : List Spec.Byte := (words state).flatMap wordToLE

theorem digest_byte (state : Array U32 4#usize) (i b : Nat) (hi : i < 4) (hb : b < 4) :
    (digestSpec state)[4 * i + b]! = (wordToLE (state.val[i]!).bv)[b]! := by
  rw [digestSpec, flatMap4_getElem! wordToLE wordToLE_length _ _ _ (by simp [words]; omega) hb,
    words_getElem! _ _ (by scalar_tac)]

theorem digest_bytes_loop.spec (state : Array U32 4#usize) (out : Array U8 16#usize) (i : Usize)
    (hi : i.val ≤ 4) (hinv : ∀ k < 4 * i.val, (out.val[k]!).bv = (digestSpec state)[k]!) :
    digest_bytes_loop state out i ⦃ r => ∀ k < 16, (r.val[k]!).bv = (digestSpec state)[k]! ⦄ := by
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
        simp only [wordToLE, UScalar.cast_bv_eq, *]
        simp
        simp [(byte_of_shr _).1, (byte_of_shr _).2.1, (byte_of_shr _).2.2.1, (byte_of_shr _).2.2.2]
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 4 - i.val
decreasing_by scalar_decr_tac

@[step] theorem digest_bytes.spec (state : Array U32 4#usize) :
    digest_bytes state ⦃ r => bytes r = digestSpec state ⦄ := by
  unfold digest_bytes
  step with digest_bytes_loop.spec as ⟨ r, hr ⟩
  apply list_ext_getElem! (n := 16) (by simp [bytes])
    (by simp only [digestSpec, flatMap4_length wordToLE wordToLE_length, words, List.length_map]; simp)
  intro k hk
  rw [← hr k hk]
  simp [bytes, List.getElem?_eq_getElem (show k < r.val.length by simp; omega)]

theorem md5_spec (msg : Slice U8) (hlen : 8 * msg.length < 2 ^ 64) :
    md5 msg ⦃ r => bytes r = Spec.Md5.hash (msgBytes msg) ⦄ := by
  unfold md5
  step with absorb.spec as ⟨ st, off, hoff, hst ⟩
  step with md.le_bit_len.spec as ⟨ L, hL ⟩
  step with md.tail.spec as ⟨ last, extra, two, ht ⟩
  have hpad : Spec.Md5.pad (msgBytes msg) = md.padded (msgBytes msg) (bytes L) := by
    rw [hL, md.padded, Spec.Md5.pad]
    simp
  step*
  all_goals
    rw [r_post, Spec.Md5.hash, hpad, ht, List.foldl_append, ← hst]
    simp [digestSpec, *]

end verissl.md5
