import Verissl.Proofs.Md5
import Verissl.Spec.Ripemd160
open Aeneas Aeneas.Std Result

/-!
# RIPEMD-160

Proofs that the Aeneas translation of `src/ripemd160.rs` computes `Spec.Ripemd160.hash`, ending in
`ripemd160_spec`. The two lines run in one loop; the proof tracks both as folds over the steps.
Message words come from ChaCha20's proven `le_word`, the padding from `Proofs/Md.lean` with a
little-endian length, as for MD5.
-/

namespace verissl.ripemd160
open Spec Spec.Ripemd160
open verissl.sha256 (words bytes msgBytes list_ext_getElem! words_getElem! wadd_bv flatMap4_getElem!
  flatMap4_length byte_of_shr)
open verissl.sha1 (rotl_bv)
open verissl.chacha20 (wordToLE_length)
open verissl.md5 (map_getElem!)

theorem R_vals : R.val.map (·.val) = Spec.Ripemd160.r := by unfold R; rfl
theorem RP_vals : RP.val.map (·.val) = Spec.Ripemd160.r' := by unfold RP; rfl
theorem S_vals : S.val.map (·.val) = Spec.Ripemd160.s := by unfold S; rfl
theorem SP_vals : SP.val.map (·.val) = Spec.Ripemd160.s' := by unfold SP; rfl

theorem tables_lt : ∀ j : Fin 80, Spec.Ripemd160.r[j.val]! < 16 ∧ Spec.Ripemd160.r'[j.val]! < 16 := by decide

theorem K_get : ∀ j : Fin 80, (K.val[j.val / 16]!).bv = Spec.Ripemd160.K j.val := by
  unfold K; decide

theorem KP_get : ∀ j : Fin 80, (KP.val[j.val / 16]!).bv = Spec.Ripemd160.K' j.val := by
  unfold KP; decide

@[step] theorem f.spec (j : Usize) (x y z : U32) : f j x y z ⦃ r => r.bv = Spec.Ripemd160.f j.val x.bv y.bv z.bv ⦄ := by
  unfold ripemd160.f
  split
  · step*; simp [Spec.Ripemd160.f, show j.val ≤ 15 by scalar_tac, *]
  · split
    · step*; simp [Spec.Ripemd160.f, show ¬ j.val ≤ 15 by scalar_tac, show j.val ≤ 31 by scalar_tac, *]
    · split
      · step*
        simp [Spec.Ripemd160.f, show ¬ j.val ≤ 15 by scalar_tac, show ¬ j.val ≤ 31 by scalar_tac,
          show j.val ≤ 47 by scalar_tac, *]
      · split
        · step*
          simp [Spec.Ripemd160.f, show ¬ j.val ≤ 15 by scalar_tac, show ¬ j.val ≤ 31 by scalar_tac,
            show ¬ j.val ≤ 47 by scalar_tac, show j.val ≤ 63 by scalar_tac, *]
        · step*
          simp [Spec.Ripemd160.f, show ¬ j.val ≤ 15 by scalar_tac, show ¬ j.val ≤ 31 by scalar_tac,
            show ¬ j.val ≤ 47 by scalar_tac, show ¬ j.val ≤ 63 by scalar_tac, *]

@[step] theorem step.spec (v : Array U32 5#usize) (fj : Usize) (x k s : U32) :
    step v fj x k s ⦃ r => words r = Spec.Ripemd160.step (words v) fj.val x.bv k.bv s.val ⦄ := by
  obtain ⟨a, b, c, d, e, hs⟩ := verissl.sha1.List.five v.val (by simp)
  have hw : words v = [a.bv, b.bv, c.bv, d.bv, e.bv] := by simp [words, hs]
  rw [hw]
  unfold ripemd160.step
  step*
  simp only [hs, List.getElem_cons_succ, List.getElem_cons_zero] at *
  subst_vars
  simp only [words, Array.make_val, List.map_cons, List.map_nil, Spec.Ripemd160.step, wadd_bv, rotl_bv,
    List.getElem!_cons_zero, List.getElem!_cons_succ, *]
  rfl

/-- The block's 16 little-endian words, as the spec reads them. -/
abbrev Xs (block : Array U8 64#usize) : List Word := (List.range 16).map (wordLEAt (bytes block))

/-- Steps `j … 79` of the left and of the right line. -/
def left (X : List Word) (j : Nat) (v : List Word) : List Word :=
  (List.range' j (80 - j)).foldl (fun v j => Spec.Ripemd160.step v j X[r[j]!]! (Spec.Ripemd160.K j) s[j]!) v

def right (X : List Word) (j : Nat) (v : List Word) : List Word :=
  (List.range' j (80 - j)).foldl (fun v j => Spec.Ripemd160.step v (79 - j) X[r'[j]!]! (K' j) s'[j]!) v

theorem left_succ (X : List Word) (j : Nat) (hj : j < 80) (v : List Word) :
    left X j v = left X (j + 1) (Spec.Ripemd160.step v j X[r[j]!]! (Spec.Ripemd160.K j) s[j]!) := by
  unfold left
  rw [show 80 - j = (80 - (j + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]

theorem right_succ (X : List Word) (j : Nat) (hj : j < 80) (v : List Word) :
    right X j v = right X (j + 1) (Spec.Ripemd160.step v (79 - j) X[r'[j]!]! (K' j) s'[j]!) := by
  unfold right
  rw [show 80 - j = (80 - (j + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]

theorem word_at (block : Array U8 64#usize) (i : Usize) (hi : i.val < 16) (x : U32)
    (hx : x.bv = wordLEAt (msgBytes (Array.to_slice block)) i.val) : x.bv = (Xs block)[i.val]! := by
  rw [hx, chacha20.to_slice_msgBytes]
  simp [Xs, hi]

theorem compress_loop.spec (block : Array U8 64#usize) (l r : Array U32 5#usize) (j : Usize) (hj : j.val ≤ 80) :
    compress_loop block l r j ⦃ l' r' =>
      words l' = left (Xs block) j.val (words l) ∧ words r' = right (Xs block) j.val (words r) ⦄ := by
  unfold compress_loop
  split
  · have hj80 : j.val < 80 := by scalar_tac
    obtain ⟨hr1, hr2⟩ := tables_lt ⟨j.val, hj80⟩
    simp only at hr1 hr2
    have hR : (R.val[j.val]!).val = Spec.Ripemd160.r[j.val]! := by rw [← R_vals, map_getElem! _ _ _ (by simp; omega)]
    have hRP : (RP.val[j.val]!).val = Spec.Ripemd160.r'[j.val]! := by rw [← RP_vals, map_getElem! _ _ _ (by simp; omega)]
    have hS : (S.val[j.val]!).val = Spec.Ripemd160.s[j.val]! := by rw [← S_vals, map_getElem! _ _ _ (by simp; omega)]
    have hSP : (SP.val[j.val]!).val = Spec.Ripemd160.s'[j.val]! := by rw [← SP_vals, map_getElem! _ _ _ (by simp; omega)]
    have hK := K_get ⟨j.val, hj80⟩
    have hKP := KP_get ⟨j.val, hj80⟩
    simp only at hK hKP
    let* ⟨ s, s_post ⟩ ← Array.to_slice.step_spec
    let* ⟨ i, i_post ⟩ ← Array.index_usize_spec
    have hi : i.val = Spec.Ripemd160.r[j.val]! := by rw [← hR, i_post]; simp_lists
    let* ⟨ i1, i1_post ⟩ ← chacha20.le_word.spec
    let* ⟨ i2, i2_post ⟩ ← Usize.div_spec
    let* ⟨ i3, i3_post ⟩ ← Array.index_usize_spec
    let* ⟨ i4, i4_post ⟩ ← Array.index_usize_spec
    let* ⟨ l1, l1_post ⟩ ← step.spec
    let* ⟨ i5, i5_post, i5_post1 ⟩ ← Usize.sub_spec
    let* ⟨ s1, s1_post ⟩ ← Array.to_slice.step_spec
    let* ⟨ i6, i6_post ⟩ ← Array.index_usize_spec
    have hi6 : i6.val = Spec.Ripemd160.r'[j.val]! := by rw [← hRP, i6_post]; simp_lists
    let* ⟨ i7, i7_post ⟩ ← chacha20.le_word.spec
    let* ⟨ i8, i8_post ⟩ ← Array.index_usize_spec
    let* ⟨ i9, i9_post ⟩ ← Array.index_usize_spec
    let* ⟨ r1, r1_post ⟩ ← step.spec
    let* ⟨ j1, j1_post ⟩ ← Usize.add_spec
    step with compress_loop.spec as ⟨ l', r', hl', hr' ⟩
    refine ⟨?_, ?_⟩
    · have e1 : i1.bv = (Xs block)[Spec.Ripemd160.r[j.val]!]! := by
        rw [← hi]; exact word_at block i (by omega) i1 (by rw [i1_post, s_post])
      have e3 : i3.bv = Spec.Ripemd160.K j.val := by rw [i3_post, ← hK]; simp_lists [i2_post]
      have e4 : i4.val = Spec.Ripemd160.s[j.val]! := by rw [i4_post, ← hS]; simp_lists
      rw [hl', left_succ _ j.val hj80 (words l), j1_post, l1_post, e1, e3, e4]
    · rw [i5_post] at r1_post
      have e7 : i7.bv = (Xs block)[Spec.Ripemd160.r'[j.val]!]! := by
        rw [← hi6]; exact word_at block i6 (by omega) i7 (by rw [i7_post, s1_post])
      have e8 : i8.bv = Spec.Ripemd160.K' j.val := by rw [i8_post, ← hKP]; simp_lists [i2_post]
      have e9 : i9.val = Spec.Ripemd160.s'[j.val]! := by rw [i9_post, ← hSP]; simp_lists
      rw [hr', right_succ _ j.val hj80 (words r), j1_post, r1_post, e7, e8, e9]
  · step*
    rw [show j.val = 80 by scalar_tac]
    exact ⟨rfl, rfl⟩
termination_by 80 - j.val
decreasing_by scalar_decr_tac

@[step] theorem compress.spec (h : Array U32 5#usize) (block : Array U8 64#usize) :
    compress h block ⦃ r => words r = Spec.Ripemd160.compress (words h) (bytes block) ⦄ := by
  unfold ripemd160.compress
  step with compress_loop.spec as ⟨ l, r, hl, hr ⟩
  step*
  have hL : (List.range 80).foldl (fun v j => Spec.Ripemd160.step v j (Xs block)[Spec.Ripemd160.r[j]!]!
      (Spec.Ripemd160.K j) Spec.Ripemd160.s[j]!) (words h) = words l := by
    rw [hl, left, List.range_eq_range']
  have hR : (List.range 80).foldl (fun v j => Spec.Ripemd160.step v (79 - j) (Xs block)[Spec.Ripemd160.r'[j]!]!
      (Spec.Ripemd160.K' j) Spec.Ripemd160.s'[j]!) (words h) = words r := by
    rw [hr, right, List.range_eq_range']
  simp only [Spec.Ripemd160.compress]
  rw [hL, hR]
  clear hL hR hl hr
  simp only [words, Array.make_val, List.map_cons, List.map_nil, wadd_bv, *]
  simp_lists

/-! ### Whole messages -/

theorem H0_words : words H0 = Spec.Ripemd160.h₀ := by
  unfold H0; rfl

theorem absorb_loop.spec (msg : Slice U8) (state : Array U32 5#usize) (off : Usize)
    (hoff : off.val ≤ msg.length) (h64 : off.val % 64 = 0)
    (hst : words state = (blocks 64 ((msgBytes msg).take off.val)).foldl Spec.Ripemd160.compress h₀) :
    absorb_loop msg state off ⦃ st off' => off'.val = 64 * (msg.length / 64) ∧
      words st = (blocks 64 ((msgBytes msg).take off'.val)).foldl Spec.Ripemd160.compress h₀ ⦄ := by
  unfold absorb_loop
  step*
  rw [off1_post, md.blocks_take_succ _ _ h64 (by simp [msgBytes]; scalar_tac), List.foldl_append,
    ← hst, ← block_post, state1_post]
  rfl
termination_by msg.length - off.val
decreasing_by scalar_decr_tac

@[step] theorem absorb.spec (msg : Slice U8) :
    absorb msg ⦃ st off => off.val = 64 * (msg.length / 64) ∧
      words st = (blocks 64 ((msgBytes msg).take off.val)).foldl Spec.Ripemd160.compress h₀ ⦄ := by
  unfold absorb
  step with absorb_loop.spec as ⟨ st, off, h1, h2 ⟩
  · simp [H0_words, blocks]
  · exact ⟨h1, h2⟩

abbrev digestSpec (state : Array U32 5#usize) : List Spec.Byte := (words state).flatMap wordToLE

theorem digest_byte (state : Array U32 5#usize) (i b : Nat) (hi : i < 5) (hb : b < 4) :
    (digestSpec state)[4 * i + b]! = (wordToLE (state.val[i]!).bv)[b]! := by
  rw [digestSpec, flatMap4_getElem! wordToLE wordToLE_length _ _ _ (by simp [words]; omega) hb,
    words_getElem! _ _ (by scalar_tac)]

theorem digest_bytes_loop.spec (state : Array U32 5#usize) (out : Array U8 20#usize) (i : Usize)
    (hi : i.val ≤ 5) (hinv : ∀ k < 4 * i.val, (out.val[k]!).bv = (digestSpec state)[k]!) :
    digest_bytes_loop state out i ⦃ r => ∀ k < 20, (r.val[k]!).bv = (digestSpec state)[k]! ⦄ := by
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
termination_by 5 - i.val
decreasing_by scalar_decr_tac

@[step] theorem digest_bytes.spec (state : Array U32 5#usize) :
    digest_bytes state ⦃ r => bytes r = digestSpec state ⦄ := by
  unfold digest_bytes
  step with digest_bytes_loop.spec as ⟨ r, hr ⟩
  apply list_ext_getElem! (n := 20) (by simp [bytes])
    (by simp only [digestSpec, flatMap4_length wordToLE wordToLE_length, words, List.length_map]; simp)
  intro k hk
  rw [← hr k hk]
  simp [bytes, List.getElem?_eq_getElem (show k < r.val.length by simp; omega)]

theorem ripemd160_spec (msg : Slice U8) (hlen : 8 * msg.length < 2 ^ 64) :
    ripemd160 msg ⦃ r => bytes r = Spec.Ripemd160.hash (msgBytes msg) ⦄ := by
  unfold ripemd160
  step with absorb.spec as ⟨ st, off, hoff, hst ⟩
  step with md.le_bit_len.spec as ⟨ L, hL ⟩
  step with md.tail.spec as ⟨ last, extra, two, ht ⟩
  have hpad : Spec.Ripemd160.pad (msgBytes msg) = md.padded (msgBytes msg) (bytes L) := by
    rw [hL, md.padded, Spec.Ripemd160.pad]
    simp
  step*
  all_goals
    rw [r_post, Spec.Ripemd160.hash, hpad, ht, List.foldl_append, ← hst]
    simp [digestSpec, *]

end verissl.ripemd160
