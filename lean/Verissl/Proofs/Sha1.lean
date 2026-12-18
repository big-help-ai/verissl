import Verissl.Proofs.Sha256
import Verissl.Spec.Sha1
open Aeneas Aeneas.Std Result

/-!
# SHA-1

Proofs that the Aeneas translation of `src/sha1.rs` computes `Spec.Sha1.hash`, ending in
`sha1_spec`. The block function follows the SHA-256 proofs in `Sha256Core` (the schedule built one
word at a time, the rounds as a fold, the final word-wise sum); the padding comes from
`Proofs/Md.lean`, shared with SHA-256.
-/

namespace verissl.sha1
open Spec Spec.Sha1
open verissl.sha256 (words bytes msgBytes list_ext_getElem! words_getElem! wadd_bv build
  foldl_range_eq_build build_length build_getElem!_of_le build_getElem! flatMap_wordToBE_getElem!
  byte_of_shr flatMap_wordToBE_length)

theorem rotl_bv (x n : U32) : (core.num.U32.rotate_left x n).bv = x.bv.rotateLeft n.val := rfl

@[step] theorem parity.spec (x y z : U32) : parity x y z ⦃ r => r.bv = Parity x.bv y.bv z.bv ⦄ := by
  unfold parity Parity; step*

@[step] theorem f.spec (t : Usize) (x y z : U32) :
    f t x y z ⦃ r => r.bv = Spec.Sha1.f t.val x.bv y.bv z.bv ⦄ := by
  unfold f
  split
  · step*; simp [Spec.Sha1.f, show t.val ≤ 19 by scalar_tac, *]
  · split
    · step*; simp [Spec.Sha1.f, show ¬ t.val ≤ 19 by scalar_tac, show t.val ≤ 39 by scalar_tac, *]
    · split
      · step*
        simp [Spec.Sha1.f, show ¬ t.val ≤ 19 by scalar_tac, show ¬ t.val ≤ 39 by scalar_tac,
          show t.val ≤ 59 by scalar_tac, *]
      · step*
        simp [Spec.Sha1.f, show ¬ t.val ≤ 19 by scalar_tac, show ¬ t.val ≤ 39 by scalar_tac,
          show ¬ t.val ≤ 59 by scalar_tac, *]

@[step] theorem k.spec (t : Usize) : k t ⦃ r => r.bv = K t.val ⦄ := by
  unfold k
  split
  · simp [K, show t.val ≤ 19 by scalar_tac]
  · split
    · simp [K, show ¬ t.val ≤ 19 by scalar_tac, show t.val ≤ 39 by scalar_tac]
    · split
      · simp [K, show ¬ t.val ≤ 19 by scalar_tac, show ¬ t.val ≤ 39 by scalar_tac,
          show t.val ≤ 59 by scalar_tac]
      · simp [K, show ¬ t.val ≤ 19 by scalar_tac, show ¬ t.val ≤ 39 by scalar_tac,
          show ¬ t.val ≤ 59 by scalar_tac]

theorem List.five {α} (l : List α) (h : l.length = 5) : ∃ a b c d e, l = [a, b, c, d, e] := by
  match l, h with
  | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩

@[step] theorem round.spec (s : Array U32 5#usize) (t : Usize) (w : U32) :
    round s t w ⦃ r => words r = Spec.Sha1.round (words s) t.val w.bv ⦄ := by
  obtain ⟨a, b, c, d, e, hs⟩ := List.five s.val (by simp)
  have hw : words s = [a.bv, b.bv, c.bv, d.bv, e.bv] := by simp [words, hs]
  rw [hw]
  unfold round
  step*
  simp only [hs, List.getElem_cons_succ, List.getElem_cons_zero] at *
  subst_vars
  simp only [words, Array.make_val, List.map_cons, List.map_nil, Spec.Sha1.round, wadd_bv, rotl_bv,
    ROTL, *]
  rfl

/-! ### The message schedule -/

def schedStep (block : List Spec.Byte) (W : List Word) (t : Nat) : Word :=
  if t < 16 then wordBEAt block t
  else ROTL 1 (W[t - 3]! ^^^ W[t - 8]! ^^^ W[t - 14]! ^^^ W[t - 16]!)

theorem schedule_eq_build (block : List Spec.Byte) :
    Spec.Sha1.schedule block = build (schedStep block) 80 := by
  unfold Spec.Sha1.schedule
  rw [← foldl_range_eq_build]
  rfl

theorem schedule_lt16 (block : List Spec.Byte) {t : Nat} (ht : t < 16) :
    (Spec.Sha1.schedule block)[t]! = wordBEAt block t := by
  rw [schedule_eq_build, build_getElem! _ (by omega)]
  simp [schedStep, ht]

theorem schedule_ge16 (block : List Spec.Byte) {t : Nat} (h1 : 16 ≤ t) (h2 : t < 80) :
    let S := Spec.Sha1.schedule block
    S[t]! = ROTL 1 (S[t - 3]! ^^^ S[t - 8]! ^^^ S[t - 14]! ^^^ S[t - 16]!) := by
  simp only [schedule_eq_build]
  rw [build_getElem! _ h2]
  simp only [schedStep, show ¬ t < 16 by omega, ite_false]
  rw [build_getElem!_of_le _ (show t ≤ 80 by omega) (show t - 3 < t by omega),
      build_getElem!_of_le _ (show t ≤ 80 by omega) (show t - 8 < t by omega),
      build_getElem!_of_le _ (show t ≤ 80 by omega) (show t - 14 < t by omega),
      build_getElem!_of_le _ (show t ≤ 80 by omega) (show t - 16 < t by omega)]

theorem schedule_loop0.spec (block : Array U8 64#usize) (w : Array U32 80#usize) (i : Usize)
    (hi : i.val ≤ 16)
    (hinv : ∀ j < i.val, (w.val[j]!).bv = (Spec.Sha1.schedule (bytes block))[j]!) :
    schedule_loop0 block w i ⦃ w' i' => i'.val = 16 ∧
      ∀ j < 16, (w'.val[j]!).bv = (Spec.Sha1.schedule (bytes block))[j]! ⦄ := by
  unfold schedule_loop0
  split
  · step*
    intro j hj
    subst a_post
    by_cases hji : j = i.val
    · subst hji
      simp_lists
      rw [i1_post, schedule_lt16 _ (by scalar_tac)]
    · have := hinv j (by scalar_tac)
      simp_lists at this ⊢
      exact this
  · step*
termination_by 16 - i.val
decreasing_by scalar_decr_tac

theorem schedule_loop1.spec (block : Array U8 64#usize) (w : Array U32 80#usize) (i : Usize)
    (hi1 : 16 ≤ i.val) (hi2 : i.val ≤ 80)
    (hinv : ∀ j < i.val, (w.val[j]!).bv = (Spec.Sha1.schedule (bytes block))[j]!) :
    schedule_loop1 w i ⦃ w' =>
      ∀ j < 80, (w'.val[j]!).bv = (Spec.Sha1.schedule (bytes block))[j]! ⦄ := by
  unfold schedule_loop1
  split
  · let* ⟨ i1, i1_post, i1_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i2, i2_post ⟩ ← Array.index_usize_spec
    let* ⟨ i3, i3_post, i3_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i4, i4_post ⟩ ← Array.index_usize_spec
    let* ⟨ i5, i5_post, i5_post1 ⟩ ← UScalar.xor_spec
    let* ⟨ i6, i6_post, i6_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i7, i7_post ⟩ ← Array.index_usize_spec
    let* ⟨ i8, i8_post, i8_post1 ⟩ ← UScalar.xor_spec
    let* ⟨ i9, i9_post, i9_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i10, i10_post ⟩ ← Array.index_usize_spec
    let* ⟨ i11, i11_post, i11_post1 ⟩ ← UScalar.xor_spec
    let* ⟨ i12, i12_post ⟩ ← core.num.U32.rotate_left.step_spec
    let* ⟨ a, a_post ⟩ ← Array.update_spec
    let* ⟨ i13, i13_post ⟩ ← Usize.add_spec
    step with schedule_loop1.spec block as ⟨ w', w'_post ⟩
    · intro j hj
      subst a_post
      by_cases hji : j = i.val
      · subst hji
        simp_lists
        rw [schedule_ge16 _ hi1 (by scalar_tac)]
        have h3 := hinv (i.val - 3) (by omega)
        have h8 := hinv (i.val - 8) (by omega)
        have h14 := hinv (i.val - 14) (by omega)
        have h16 := hinv (i.val - 16) (by omega)
        simp_lists at h3 h8 h14 h16
        simp only [i1_post, i3_post, i6_post, i9_post] at i2_post i4_post i7_post i10_post
        simp only [i12_post, rotl_bv, i11_post1, i8_post1, i5_post1, i2_post, i4_post, i7_post,
          i10_post, h3, h8, h14, h16, ROTL]
        rfl
      · have := hinv j (by scalar_tac)
        simp_lists at this ⊢
        exact this
    · rename_i j hj; exact w'_post j hj
  · step*
termination_by 80 - i.val
decreasing_by scalar_decr_tac

@[simp] theorem schedule_length (block : List Spec.Byte) : (Spec.Sha1.schedule block).length = 80 := by
  simp [schedule_eq_build]

@[step] theorem schedule.spec (block : Array U8 64#usize) :
    schedule block ⦃ w => words w = Spec.Sha1.schedule (bytes block) ⦄ := by
  unfold schedule
  step with schedule_loop0.spec as ⟨ w1, i, hi, hw1 ⟩
  step with schedule_loop1.spec block as ⟨ w2, hw2 ⟩
  apply list_ext_getElem! (n := 80) (by simp [words]) (by simp)
  intro j hj
  rw [words_getElem! _ _ (by scalar_tac), hw2 j hj]

/-! ### One block -/

/-- `rounds W i v` runs rounds `i … 79` of step 3 on the working variables `v`. -/
def rounds (W : List Word) (i : Nat) (v : List Word) : List Word :=
  (List.range' i (80 - i)).foldl (fun v t => Spec.Sha1.round v t W[t]!) v

theorem rounds_succ (W : List Word) (i : Nat) (hi : i < 80) (v : List Word) :
    rounds W i v = rounds W (i + 1) (Spec.Sha1.round v i W[i]!) := by
  unfold rounds
  rw [show 80 - i = (80 - (i + 1)) + 1 by omega, List.range'_succ]
  rfl

theorem rounds_end (W : List Word) (v : List Word) : rounds W 80 v = v := rfl

theorem compress_loop0.spec (w : Array U32 80#usize) (s : Array U32 5#usize) (i : Usize)
    (hi : i.val ≤ 80) :
    compress_loop0 w s i ⦃ r => words r = rounds (words w) i.val (words s) ⦄ := by
  unfold compress_loop0
  split
  · step*
    rw [rounds_succ _ _ (by scalar_tac), words_getElem! _ _ (by scalar_tac), r_post, s1_post]
    simp_lists [*]
  · step*
    have : i.val = 80 := by scalar_tac
    rw [this, rounds_end]
termination_by 80 - i.val
decreasing_by scalar_decr_tac

theorem compress_loop1.spec (state s out : Array U32 5#usize) (j : Usize) (hj : j.val ≤ 5)
    (hinv : ∀ k < j.val, (out.val[k]!).bv = (state.val[k]!).bv + (s.val[k]!).bv) :
    compress_loop1 state s out j ⦃ r =>
      ∀ k < 5, (r.val[k]!).bv = (state.val[k]!).bv + (s.val[k]!).bv ⦄ := by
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
termination_by 5 - j.val
decreasing_by scalar_decr_tac

@[step] theorem compress.spec (state : Array U32 5#usize) (block : Array U8 64#usize) :
    compress state block ⦃ r => words r = Spec.Sha1.compress (words state) (bytes block) ⦄ := by
  unfold compress
  step*
  step with compress_loop0.spec as ⟨ v, hv ⟩
  step with compress_loop1.spec as ⟨ r, hr ⟩
  have hv' : (List.range 80).foldl (fun v t => Spec.Sha1.round v t (Spec.Sha1.schedule (bytes block))[t]!)
      (words state) = words v := by
    rw [hv, rounds, List.range_eq_range', w_post]
  simp only [Spec.Sha1.compress]
  rw [hv']
  apply list_ext_getElem! (n := 5) (by simp [words]) (by simp [words])
  intro k hk
  rw [words_getElem! _ _ (by scalar_tac), hr k hk]
  simp [words, hk]

/-! ### Whole messages -/

theorem H0_words : words H0 = Spec.Sha1.H₀ := by
  unfold H0; rfl

theorem absorb_loop.spec (msg : Slice U8) (state : Array U32 5#usize) (off : Usize)
    (hoff : off.val ≤ msg.length) (h64 : off.val % 64 = 0)
    (hst : words state = (blocks 64 ((msgBytes msg).take off.val)).foldl Spec.Sha1.compress H₀) :
    absorb_loop msg state off ⦃ st off' => off'.val = 64 * (msg.length / 64) ∧
      words st = (blocks 64 ((msgBytes msg).take off'.val)).foldl Spec.Sha1.compress H₀ ⦄ := by
  unfold absorb_loop
  step*
  rw [off1_post, md.blocks_take_succ _ _ h64 (by simp [msgBytes]; scalar_tac), List.foldl_append,
    ← hst, ← block_post, state1_post]
  rfl
termination_by msg.length - off.val
decreasing_by scalar_decr_tac

@[step] theorem absorb.spec (msg : Slice U8) :
    absorb msg ⦃ st off => off.val = 64 * (msg.length / 64) ∧
      words st = (blocks 64 ((msgBytes msg).take off.val)).foldl Spec.Sha1.compress H₀ ⦄ := by
  unfold absorb
  step with absorb_loop.spec as ⟨ st, off, h1, h2 ⟩
  · simp [H0_words, blocks]
  · exact ⟨h1, h2⟩

abbrev digestSpec (state : Array U32 5#usize) : List Spec.Byte := (words state).flatMap wordToBE

theorem digest_byte (state : Array U32 5#usize) (i b : Nat) (hi : i < 5) (hb : b < 4) :
    (digestSpec state)[4 * i + b]! = (wordToBE (state.val[i]!).bv)[b]! := by
  rw [digestSpec, flatMap_wordToBE_getElem! _ _ _ (by simp [words]; omega) hb,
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
        simp only [wordToBE, UScalar.cast_bv_eq, *]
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
    (by simp only [digestSpec, flatMap_wordToBE_length, words, List.length_map]; simp)
  intro k hk
  rw [← hr k hk]
  simp [bytes, List.getElem?_eq_getElem (show k < r.val.length by simp; omega)]

theorem sha1_spec (msg : Slice U8) (hlen : 8 * msg.length < 2 ^ 64) :
    sha1 msg ⦃ r => bytes r = Spec.Sha1.hash (msgBytes msg) ⦄ := by
  unfold sha1
  step with absorb.spec as ⟨ st, off, hoff, hst ⟩
  step with md.be_bit_len.spec as ⟨ L, hL ⟩
  step with md.tail.spec as ⟨ last, extra, two, ht ⟩
  have hpad : Spec.Sha256.pad (msgBytes msg) = md.padded (msgBytes msg) (bytes L) := by
    rw [hL, md.padded, Spec.Sha256.pad]
    simp
  step*
  all_goals
    rw [r_post, Spec.Sha1.hash, hpad, ht, List.foldl_append, ← hst]
    simp [digestSpec, *]

end verissl.sha1
