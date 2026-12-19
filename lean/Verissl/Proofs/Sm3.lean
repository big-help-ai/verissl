import Verissl.Proofs.Sha1
import Verissl.Spec.Sm3
open Aeneas Aeneas.Std Result

/-!
# SM3

Proofs that the Aeneas translation of `src/sm3.rs` computes `Spec.Sm3.hash`, ending in `sm3_spec`.
The structure follows SHA-256 (`Sha256Core`): the expansion built one word at a time, the 64 rounds
as a fold, then the word-wise XOR with the previous state. Big-endian word reads, the padding and
the digest output are SHA-256's proven functions.
-/

namespace verissl.sm3
open Spec Spec.Sm3
open verissl.sha256 (words bytes msgBytes list_ext_getElem! words_getElem! wadd_bv build
  foldl_range_eq_build build_length build_getElem!_of_le build_getElem! digestSpec)
open verissl.sha1 (rotl_bv)

@[step] theorem t.spec (j : Usize) : t j ⦃ r => r.bv = T j.val ⦄ := by
  unfold t
  split
  · simp [T, show j.val ≤ 15 by scalar_tac]
  · simp [T, show ¬ j.val ≤ 15 by scalar_tac]

@[step] theorem ff.spec (j : Usize) (x y z : U32) : ff j x y z ⦃ r => r.bv = FF j.val x.bv y.bv z.bv ⦄ := by
  unfold ff
  split
  · step*; simp [FF, show j.val ≤ 15 by scalar_tac, *]
  · step*; simp [FF, show ¬ j.val ≤ 15 by scalar_tac, *]

@[step] theorem gg.spec (j : Usize) (x y z : U32) : gg j x y z ⦃ r => r.bv = GG j.val x.bv y.bv z.bv ⦄ := by
  unfold gg
  split
  · step*; simp [GG, show j.val ≤ 15 by scalar_tac, *]
  · step*; simp [GG, show ¬ j.val ≤ 15 by scalar_tac, *]

@[step] theorem p0.spec (x : U32) : p0 x ⦃ r => r.bv = P0 x.bv ⦄ := by
  unfold p0 P0 ROTL; step*; simp [*, rotl_bv]

@[step] theorem p1.spec (x : U32) : p1 x ⦃ r => r.bv = P1 x.bv ⦄ := by
  unfold p1 P1 ROTL; step*; simp [*, rotl_bv]

@[step] theorem round.spec (v : Array U32 8#usize) (j : Usize) (w w1 : U32) :
    round v j w w1 ⦃ r => words r = Spec.Sm3.round (words v) j.val w.bv w1.bv ⦄ := by
  obtain ⟨a, b, c, d, e, f, g, h, hs⟩ := verissl.sha256.List.eight v.val (by simp)
  have hw : words v = [a.bv, b.bv, c.bv, d.bv, e.bv, f.bv, g.bv, h.bv] := by simp [words, hs]
  rw [hw]
  unfold round
  step*
  simp only [hs, List.getElem_cons_succ, List.getElem_cons_zero] at *
  have h5 : i5.val = j.val % 32 := by
    rw [i5_post, UScalar.cast_val_eq, i4_post]; simp; omega
  subst_vars
  simp only [words, Array.make_val, List.map_cons, List.map_nil, Spec.Sm3.round, wadd_bv, rotl_bv, ROTL,
    List.getElem!_cons_zero, List.getElem!_cons_succ, *]
  rfl

/-! ### Message expansion -/

def expStep (block : List Spec.Byte) (W : List Word) (j : Nat) : Word :=
  if j < 16 then wordBEAt block j
  else P1 (W[j - 16]! ^^^ W[j - 9]! ^^^ ROTL 15 W[j - 3]!) ^^^ ROTL 7 W[j - 13]! ^^^ W[j - 6]!

theorem expand_eq_build (block : List Spec.Byte) : Spec.Sm3.expand block = build (expStep block) 68 := by
  unfold Spec.Sm3.expand
  rw [← foldl_range_eq_build]
  rfl

theorem expand_lt16 (block : List Spec.Byte) {j : Nat} (hj : j < 16) :
    (Spec.Sm3.expand block)[j]! = wordBEAt block j := by
  rw [expand_eq_build, build_getElem! _ (by omega)]
  simp [expStep, hj]

theorem expand_ge16 (block : List Spec.Byte) {j : Nat} (h1 : 16 ≤ j) (h2 : j < 68) :
    let W := Spec.Sm3.expand block
    W[j]! = P1 (W[j - 16]! ^^^ W[j - 9]! ^^^ ROTL 15 W[j - 3]!) ^^^ ROTL 7 W[j - 13]! ^^^ W[j - 6]! := by
  simp only [expand_eq_build]
  rw [build_getElem! _ h2]
  simp only [expStep, show ¬ j < 16 by omega, ite_false]
  rw [build_getElem!_of_le _ (show j ≤ 68 by omega) (show j - 16 < j by omega),
      build_getElem!_of_le _ (show j ≤ 68 by omega) (show j - 9 < j by omega),
      build_getElem!_of_le _ (show j ≤ 68 by omega) (show j - 3 < j by omega),
      build_getElem!_of_le _ (show j ≤ 68 by omega) (show j - 13 < j by omega),
      build_getElem!_of_le _ (show j ≤ 68 by omega) (show j - 6 < j by omega)]

theorem expand_loop0.spec (block : Array U8 64#usize) (w : Array U32 68#usize) (i : Usize)
    (hi : i.val ≤ 16)
    (hinv : ∀ j < i.val, (w.val[j]!).bv = (Spec.Sm3.expand (bytes block))[j]!) :
    expand_loop0 block w i ⦃ w' i' => i'.val = 16 ∧
      ∀ j < 16, (w'.val[j]!).bv = (Spec.Sm3.expand (bytes block))[j]! ⦄ := by
  unfold expand_loop0
  split
  · step*
    intro j hj
    subst a_post
    by_cases hji : j = i.val
    · subst hji
      simp_lists
      rw [i1_post, expand_lt16 _ (by scalar_tac)]
    · have := hinv j (by scalar_tac)
      simp_lists at this ⊢
      exact this
  · step*
termination_by 16 - i.val
decreasing_by scalar_decr_tac

set_option maxRecDepth 4000 in
theorem expand_loop1.spec (block : Array U8 64#usize) (w : Array U32 68#usize) (i : Usize)
    (hi1 : 16 ≤ i.val) (hi2 : i.val ≤ 68)
    (hinv : ∀ j < i.val, (w.val[j]!).bv = (Spec.Sm3.expand (bytes block))[j]!) :
    expand_loop1 w i ⦃ w' =>
      ∀ j < 68, (w'.val[j]!).bv = (Spec.Sm3.expand (bytes block))[j]! ⦄ := by
  unfold expand_loop1
  split
  · let* ⟨ i1, i1_post, i1_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i2, i2_post ⟩ ← Array.index_usize_spec
    let* ⟨ i3, i3_post, i3_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i4, i4_post ⟩ ← Array.index_usize_spec
    let* ⟨ i5, i5_post, i5_post1 ⟩ ← UScalar.xor_spec
    let* ⟨ i6, i6_post, i6_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i7, i7_post ⟩ ← Array.index_usize_spec
    let* ⟨ i8, i8_post ⟩ ← core.num.U32.rotate_left.step_spec
    let* ⟨ i9, i9_post, i9_post1 ⟩ ← UScalar.xor_spec
    let* ⟨ i10, i10_post ⟩ ← p1.spec
    let* ⟨ i11, i11_post, i11_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i12, i12_post ⟩ ← Array.index_usize_spec
    let* ⟨ i13, i13_post ⟩ ← core.num.U32.rotate_left.step_spec
    let* ⟨ i14, i14_post, i14_post1 ⟩ ← UScalar.xor_spec
    let* ⟨ i15, i15_post, i15_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i16, i16_post ⟩ ← Array.index_usize_spec
    let* ⟨ i17, i17_post, i17_post1 ⟩ ← UScalar.xor_spec
    let* ⟨ a, a_post ⟩ ← Array.update_spec
    let* ⟨ i18, i18_post ⟩ ← Usize.add_spec
    step with expand_loop1.spec block as ⟨ w', w'_post ⟩
    · intro j hj
      subst a_post
      by_cases hji : j = i.val
      · subst hji
        simp_lists
        rw [expand_ge16 _ hi1 (by scalar_tac)]
        have h16 := hinv (i.val - 16) (by omega)
        have h9 := hinv (i.val - 9) (by omega)
        have h3 := hinv (i.val - 3) (by omega)
        have h13 := hinv (i.val - 13) (by omega)
        have h6 := hinv (i.val - 6) (by omega)
        simp_lists at h16 h9 h3 h13 h6
        simp only [i1_post, i3_post, i6_post, i11_post, i15_post] at i2_post i4_post i7_post i12_post i16_post
        simp only [i17_post1, i14_post1, i10_post, i9_post1, i5_post1, i8_post, i13_post, rotl_bv, ROTL,
          i2_post, i4_post, i7_post, i12_post, i16_post, h16, h9, h3, h13, h6]
        rfl
      · have := hinv j (by scalar_tac)
        simp_lists at this ⊢
        exact this
    · rename_i j hj; exact w'_post j hj
  · step*
termination_by 68 - i.val
decreasing_by scalar_decr_tac

@[simp] theorem expand_length (block : List Spec.Byte) : (Spec.Sm3.expand block).length = 68 := by
  simp [expand_eq_build]

@[step] theorem expand.spec (block : Array U8 64#usize) :
    expand block ⦃ w => words w = Spec.Sm3.expand (bytes block) ⦄ := by
  unfold expand
  step with expand_loop0.spec as ⟨ w1, i, hi, hw1 ⟩
  step with expand_loop1.spec block as ⟨ w2, hw2 ⟩
  apply list_ext_getElem! (n := 68) (by simp [words]) (by simp)
  intro j hj
  rw [words_getElem! _ _ (by scalar_tac), hw2 j hj]

/-! ### One block -/

/-- `rounds W j v` runs rounds `j … 63` on the registers `v`. -/
def rounds (W : List Word) (j : Nat) (v : List Word) : List Word :=
  (List.range' j (64 - j)).foldl (fun v j => Spec.Sm3.round v j W[j]! (W[j]! ^^^ W[j + 4]!)) v

theorem rounds_succ (W : List Word) (j : Nat) (hj : j < 64) (v : List Word) :
    rounds W j v = rounds W (j + 1) (Spec.Sm3.round v j W[j]! (W[j]! ^^^ W[j + 4]!)) := by
  unfold rounds
  rw [show 64 - j = (64 - (j + 1)) + 1 by omega, List.range'_succ]
  rfl

theorem compress_loop0.spec (w : Array U32 68#usize) (v : Array U32 8#usize) (j : Usize)
    (hj : j.val ≤ 64) :
    compress_loop0 w v j ⦃ r => words r = rounds (words w) j.val (words v) ⦄ := by
  unfold compress_loop0
  split
  · step*
    rw [rounds_succ _ _ (by scalar_tac), words_getElem! _ _ (by scalar_tac),
      words_getElem! _ _ (by scalar_tac), r_post, v1_post]
    simp_lists [*]
  · step*
    rw [show j.val = 64 by scalar_tac]
    rfl
termination_by 64 - j.val
decreasing_by scalar_decr_tac

theorem compress_loop1.spec (state s out : Array U32 8#usize) (k : Usize) (hk : k.val ≤ 8)
    (hinv : ∀ m < k.val, (out.val[m]!).bv = (state.val[m]!).bv ^^^ (s.val[m]!).bv) :
    compress_loop1 state s out k ⦃ r =>
      ∀ m < 8, (r.val[m]!).bv = (state.val[m]!).bv ^^^ (s.val[m]!).bv ⦄ := by
  unfold compress_loop1
  split
  · step*
    intro m hm
    subst a_post
    by_cases hmk : m = k.val
    · subst hmk
      simp_lists [*]
    · have := hinv m (by scalar_tac)
      simp_lists at this ⊢
      exact this
  · step*
termination_by 8 - k.val
decreasing_by scalar_decr_tac

@[step] theorem compress.spec (state : Array U32 8#usize) (block : Array U8 64#usize) :
    compress state block ⦃ r => words r = Spec.Sm3.compress (words state) (bytes block) ⦄ := by
  unfold compress
  step*
  step with compress_loop0.spec as ⟨ v, hv ⟩
  step with compress_loop1.spec as ⟨ r, hr ⟩
  have hv' : (List.range 64).foldl (fun v j => Spec.Sm3.round v j (Spec.Sm3.expand (bytes block))[j]!
      ((Spec.Sm3.expand (bytes block))[j]! ^^^ (Spec.Sm3.expand (bytes block))[j + 4]!))
      (words state) = words v := by
    rw [hv, rounds, List.range_eq_range', w_post]
  simp only [Spec.Sm3.compress]
  rw [hv']
  apply list_ext_getElem! (n := 8) (by simp [words]) (by simp [words])
  intro m hm
  rw [words_getElem! _ _ (by scalar_tac), hr m hm]
  simp [words, hm]

/-! ### Whole messages -/

theorem IV_words : words IV = Spec.Sm3.IV := by
  unfold IV; rfl

theorem absorb_loop.spec (msg : Slice U8) (state : Array U32 8#usize) (off : Usize)
    (hoff : off.val ≤ msg.length) (h64 : off.val % 64 = 0)
    (hst : words state = (blocks 64 ((msgBytes msg).take off.val)).foldl Spec.Sm3.compress Spec.Sm3.IV) :
    absorb_loop msg state off ⦃ st off' => off'.val = 64 * (msg.length / 64) ∧
      words st = (blocks 64 ((msgBytes msg).take off'.val)).foldl Spec.Sm3.compress Spec.Sm3.IV ⦄ := by
  unfold absorb_loop
  step*
  rw [off1_post, md.blocks_take_succ _ _ h64 (by simp [msgBytes]; scalar_tac), List.foldl_append,
    ← hst, ← block_post, state1_post]
  rfl
termination_by msg.length - off.val
decreasing_by scalar_decr_tac

@[step] theorem absorb.spec (msg : Slice U8) :
    absorb msg ⦃ st off => off.val = 64 * (msg.length / 64) ∧
      words st = (blocks 64 ((msgBytes msg).take off.val)).foldl Spec.Sm3.compress Spec.Sm3.IV ⦄ := by
  unfold absorb
  step with absorb_loop.spec as ⟨ st, off, h1, h2 ⟩
  · simp [IV_words, blocks]
  · exact ⟨h1, h2⟩

theorem sm3_spec (msg : Slice U8) (hlen : 8 * msg.length < 2 ^ 64) :
    sm3 msg ⦃ r => bytes r = Spec.Sm3.hash (msgBytes msg) ⦄ := by
  unfold sm3
  step with absorb.spec as ⟨ st, off, hoff, hst ⟩
  step with md.be_bit_len.spec as ⟨ L, hL ⟩
  step with md.tail.spec as ⟨ last, extra, two, ht ⟩
  have hpad : Spec.Sha256.pad (msgBytes msg) = md.padded (msgBytes msg) (bytes L) := by
    rw [hL, md.padded, Spec.Sha256.pad]
    simp
  step*
  all_goals
    rw [r_post, Spec.Sm3.hash, hpad, ht, List.foldl_append, ← hst]
    simp [digestSpec, *]

end verissl.sm3
