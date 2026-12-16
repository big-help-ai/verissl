import Verissl.Extracted.Funs
import Verissl.Spec.Sha256
open Aeneas Aeneas.Std Result

/-!
# SHA-256 core: one block

Proofs that the Aeneas translation of the Rust helpers (`ch`, `maj`, the Σ/σ functions, `be_word`,
`round`, `schedule`, `compress`) computes the functions of the same names in
`Verissl.Spec.Sha256`. Each `@[step]` theorem says the Rust function returns `ok` and its result,
read as bit vectors, equals the spec. Loops are proved by recursion on the loop counter with an
invariant over the prefix computed so far.
-/

namespace verissl.sha256
open Spec Spec.Sha256

theorem rotr_bv (x n : U32) : (core.num.U32.rotate_right x n).bv = x.bv.rotateRight n.val := rfl
@[simp] theorem wadd_bv (x y : U32) : (core.num.U32.wrapping_add x y).bv = x.bv + y.bv := rfl

@[step] theorem ch.spec (x y z : U32) : ch x y z ⦃ r => r.bv = Ch x.bv y.bv z.bv ⦄ := by
  unfold ch Ch; step*; subst_vars; simp only [UScalar.bv_xor, UScalar.bv_not, *]

@[step] theorem maj.spec (x y z : U32) : maj x y z ⦃ r => r.bv = Maj x.bv y.bv z.bv ⦄ := by
  unfold maj Maj; step*

@[step] theorem big_sigma0.spec (x : U32) : big_sigma0 x ⦃ r => r.bv = BSIG0 x.bv ⦄ := by
  unfold big_sigma0 BSIG0 ROTR; step*; subst_vars; simp only [UScalar.bv_xor, *, rotr_bv]; rfl

@[step] theorem big_sigma1.spec (x : U32) : big_sigma1 x ⦃ r => r.bv = BSIG1 x.bv ⦄ := by
  unfold big_sigma1 BSIG1 ROTR; step*; subst_vars; simp only [UScalar.bv_xor, *, rotr_bv]; rfl

@[step] theorem small_sigma0.spec (x : U32) : small_sigma0 x ⦃ r => r.bv = SSIG0 x.bv ⦄ := by
  unfold small_sigma0 SSIG0 ROTR SHR; step*; subst_vars; simp only [UScalar.bv_xor, *, rotr_bv]; rfl

@[step] theorem small_sigma1.spec (x : U32) : small_sigma1 x ⦃ r => r.bv = SSIG1 x.bv ⦄ := by
  unfold small_sigma1 SSIG1 ROTR SHR; step*; subst_vars; simp only [UScalar.bv_xor, *, rotr_bv]; rfl

/-- The working variables as the spec sees them. -/
abbrev words {n : Usize} (s : Array U32 n) : List Word := s.val.map (·.bv)

theorem List.eight {α} (l : List α) (h : l.length = 8) :
    ∃ a b c d e f g h', l = [a, b, c, d, e, f, g, h'] := by
  match l, h with
  | [a, b, c, d, e, f, g, h'], _ => exact ⟨a, b, c, d, e, f, g, h', rfl⟩

@[step] theorem round.spec (s : Array U32 8#usize) (k w : U32) :
    round s k w ⦃ r => words r = Spec.Sha256.round (words s) k.bv w.bv ⦄ := by
  obtain ⟨a, b, c, d, e, f, g, h, hs⟩ := List.eight s.val (by simp)
  have hw : words s = [a.bv, b.bv, c.bv, d.bv, e.bv, f.bv, g.bv, h.bv] := by simp [words, hs]
  rw [hw]
  unfold round
  step*
  simp only [hs, List.getElem_cons_succ, List.getElem_cons_zero] at *
  subst_vars
  simp only [words, Array.make_val, List.map_cons, List.map_nil, Sha256.round, wadd_bv, *]


abbrev bytes {n : Usize} (s : Array U8 n) : List Spec.Byte := s.val.map (·.bv)

theorem pack_be (a b c d : BitVec 8) :
    a.zeroExtend 32 <<< 24 ||| b.zeroExtend 32 <<< 16 ||| c.zeroExtend 32 <<< 8 ||| d.zeroExtend 32
      = wordBE a b c d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold wordBE
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem bytes_get {n : Usize} (s : Array U8 n) (i : Nat) (h : i < s.val.length) :
    (s.val[i]).bv = (bytes s)[i]! := by
  simp [bytes, List.getElem?_eq_getElem h]

@[step] theorem be_word.spec (block : Array U8 64#usize) (i : Usize) (hi : i.val < 16) :
    be_word block i ⦃ r => r.bv = wordBEAt (bytes block) i.val ⦄ := by
  unfold be_word
  step*
  simp only [UScalar.bv_or, i14_post1, i9_post1, i13_post1, i4_post1, i8_post1, i3_post, i7_post,
    i12_post, i17_post, UScalar.cast_bv_eq, i2_post, i6_post, i11_post, i16_post, bytes_get,
    i1_post, i5_post, i10_post, i15_post, wordBEAt]
  exact pack_be _ _ _ _


/-! ### Lists built one element at a time -/

def build {α} (g : List α → Nat → α) : Nat → List α
  | 0 => []
  | n + 1 => build g n ++ [g (build g n) n]

theorem foldl_range_eq_build {α} (g : List α → Nat → α) (n : Nat) :
    (List.range n).foldl (init := []) (fun W t => W ++ [g W t]) = build g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, List.foldl_append, ih, build]

@[simp] theorem build_length {α} (g : List α → Nat → α) (n : Nat) : (build g n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [build, ih]

theorem build_getElem!_of_le {α} [Inhabited α] (g : List α → Nat → α) {m n j : Nat}
    (hmn : m ≤ n) (hj : j < m) : (build g n)[j]! = (build g m)[j]! := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · rw [← ih (by omega)]
      simp only [build]
      rw [getElem!_pos (build g n ++ _) j (by simp; omega), getElem!_pos (build g n) j (by simp; omega)]
      simp [List.getElem_append_left (show j < (build g n).length by simp; omega)]
    · have : m = n + 1 := by omega
      subst this; rfl

theorem build_getElem! {α} [Inhabited α] (g : List α → Nat → α) {n t : Nat} (ht : t < n) :
    (build g n)[t]! = g (build g t) t := by
  rw [build_getElem!_of_le g ht (Nat.lt_succ_self t)]
  simp [build]

/-! ### The message schedule -/

def schedStep (block : List Spec.Byte) (W : List Word) (t : Nat) : Word :=
  if t < 16 then wordBEAt block t
  else SSIG1 W[t - 2]! + W[t - 7]! + SSIG0 W[t - 15]! + W[t - 16]!

theorem schedule_eq_build (block : List Spec.Byte) :
    Spec.Sha256.schedule block = build (schedStep block) 64 := by
  unfold Spec.Sha256.schedule
  rw [← foldl_range_eq_build]
  rfl

theorem schedule_lt16 (block : List Spec.Byte) {t : Nat} (ht : t < 16) :
    (Spec.Sha256.schedule block)[t]! = wordBEAt block t := by
  rw [schedule_eq_build, build_getElem! _ (by omega)]
  simp [schedStep, ht]

theorem schedule_ge16 (block : List Spec.Byte) {t : Nat} (h1 : 16 ≤ t) (h2 : t < 64) :
    let S := Spec.Sha256.schedule block
    S[t]! = SSIG1 S[t - 2]! + S[t - 7]! + SSIG0 S[t - 15]! + S[t - 16]! := by
  simp only [schedule_eq_build]
  rw [build_getElem! _ h2]
  simp only [schedStep, show ¬ t < 16 by omega, ite_false]
  rw [build_getElem!_of_le _ (show t ≤ 64 by omega) (show t - 2 < t by omega),
      build_getElem!_of_le _ (show t ≤ 64 by omega) (show t - 7 < t by omega),
      build_getElem!_of_le _ (show t ≤ 64 by omega) (show t - 15 < t by omega),
      build_getElem!_of_le _ (show t ≤ 64 by omega) (show t - 16 < t by omega)]


theorem schedule_loop0.spec (block : Array U8 64#usize) (w : Array U32 64#usize) (i : Usize)
    (hi : i.val ≤ 16)
    (hinv : ∀ j < i.val, (w.val[j]!).bv = (Spec.Sha256.schedule (bytes block))[j]!) :
    schedule_loop0 block w i ⦃ w' i' => i'.val = 16 ∧
      ∀ j < 16, (w'.val[j]!).bv = (Spec.Sha256.schedule (bytes block))[j]! ⦄ := by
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


theorem schedule_loop1.spec (block : Array U8 64#usize) (w : Array U32 64#usize) (i : Usize)
    (hi1 : 16 ≤ i.val) (hi2 : i.val ≤ 64)
    (hinv : ∀ j < i.val, (w.val[j]!).bv = (Spec.Sha256.schedule (bytes block))[j]!) :
    schedule_loop1 w i ⦃ w' =>
      ∀ j < 64, (w'.val[j]!).bv = (Spec.Sha256.schedule (bytes block))[j]! ⦄ := by
  unfold schedule_loop1
  split
  · let* ⟨ i1, i1_post, i1_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i2, i2_post ⟩ ← Array.index_usize_spec
    let* ⟨ i3, i3_post ⟩ ← small_sigma1.spec
    let* ⟨ i4, i4_post, i4_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i5, i5_post ⟩ ← Array.index_usize_spec
    let* ⟨ i6, i6_post ⟩ ← core.num.U32.wrapping_add.step_spec
    let* ⟨ i7, i7_post, i7_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i8, i8_post ⟩ ← Array.index_usize_spec
    let* ⟨ i9, i9_post ⟩ ← small_sigma0.spec
    let* ⟨ i10, i10_post ⟩ ← core.num.U32.wrapping_add.step_spec
    let* ⟨ i11, i11_post, i11_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i12, i12_post ⟩ ← Array.index_usize_spec
    let* ⟨ i13, i13_post ⟩ ← core.num.U32.wrapping_add.step_spec
    let* ⟨ a, a_post ⟩ ← Array.update_spec
    let* ⟨ i14, i14_post ⟩ ← Usize.add_spec
    step with schedule_loop1.spec block as ⟨ w', w'_post ⟩
    · intro j hj
      subst a_post
      by_cases hji : j = i.val
      · subst hji
        simp_lists
        rw [schedule_ge16 _ hi1 (by scalar_tac)]
        have h2 := hinv (i.val - 2) (by omega)
        have h7 := hinv (i.val - 7) (by omega)
        have h15 := hinv (i.val - 15) (by omega)
        have h16 := hinv (i.val - 16) (by omega)
        simp_lists at h2 h7 h15 h16
        simp only [i1_post, i4_post, i7_post, i11_post] at i2_post i5_post i8_post i12_post
        simp only [i13_post, i10_post, i6_post, wadd_bv, i3_post, i9_post, i2_post, i5_post,
          i8_post, i12_post, h2, h7, h15, h16]
      · have := hinv j (by scalar_tac)
        simp_lists at this ⊢
        exact this
    · rename_i j hj; exact w'_post j hj
  · step*
termination_by 64 - i.val
decreasing_by scalar_decr_tac


theorem list_ext_getElem! {α} [Inhabited α] {l₁ l₂ : List α} {n : Nat}
    (h₁ : l₁.length = n) (h₂ : l₂.length = n) (h : ∀ j < n, l₁[j]! = l₂[j]!) : l₁ = l₂ := by
  apply List.ext_getElem (by omega)
  intro j hj₁ hj₂
  have := h j (by omega)
  simpa [List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂] using this

theorem words_getElem! {n : Usize} (s : Array U32 n) (j : Nat) (hj : j < n.val) :
    (words s)[j]! = (s.val[j]!).bv := by
  have : j < s.val.length := by simp [hj]
  simp [words, List.getElem?_eq_getElem this]

@[simp] theorem schedule_length (block : List Spec.Byte) : (Spec.Sha256.schedule block).length = 64 := by
  simp [schedule_eq_build]

@[step] theorem schedule.spec (block : Array U8 64#usize) :
    schedule block ⦃ w => words w = Spec.Sha256.schedule (bytes block) ⦄ := by
  unfold schedule
  step with schedule_loop0.spec as ⟨ w1, i, hi, hw1 ⟩
  step with schedule_loop1.spec block as ⟨ w2, hw2 ⟩
  apply list_ext_getElem! (n := 64) (by simp [words]) (by simp)
  intro j hj
  rw [words_getElem! _ _ (by scalar_tac), hw2 j hj]


theorem K_words : words K = Spec.Sha256.K := by
  unfold K; rfl

theorem H0_words : words H0 = Spec.Sha256.H₀ := by
  unfold H0; rfl

/-- `rounds W i v` runs rounds `i … 63` of step 3 on the working variables `v`. -/
def rounds (W : List Word) (i : Nat) (v : List Word) : List Word :=
  (List.range' i (64 - i)).foldl (fun v t => Spec.Sha256.round v Spec.Sha256.K[t]! W[t]!) v

theorem rounds_succ (W : List Word) (i : Nat) (hi : i < 64) (v : List Word) :
    rounds W i v = rounds W (i + 1) (Spec.Sha256.round v Spec.Sha256.K[i]! W[i]!) := by
  unfold rounds
  rw [show 64 - i = (64 - (i + 1)) + 1 by omega, List.range'_succ]
  rfl

theorem rounds_end (W : List Word) (v : List Word) : rounds W 64 v = v := rfl

theorem compress_loop0.spec (w : Array U32 64#usize) (s : Array U32 8#usize) (i : Usize)
    (hi : i.val ≤ 64) :
    compress_loop0 w s i ⦃ r => words r = rounds (words w) i.val (words s) ⦄ := by
  unfold compress_loop0
  split
  · step*
    rw [rounds_succ _ _ (by scalar_tac), ← K_words, words_getElem! _ _ (by scalar_tac),
      words_getElem! _ _ (by scalar_tac), r_post, i3_post, s1_post]
    simp_lists [*]
  · step*
    have : i.val = 64 := by scalar_tac
    rw [this, rounds_end]
termination_by 64 - i.val
decreasing_by scalar_decr_tac


theorem compress_loop1.spec (state s out : Array U32 8#usize) (j : Usize) (hj : j.val ≤ 8)
    (hinv : ∀ k < j.val, (out.val[k]!).bv = (state.val[k]!).bv + (s.val[k]!).bv) :
    compress_loop1 state s out j ⦃ r =>
      ∀ k < 8, (r.val[k]!).bv = (state.val[k]!).bv + (s.val[k]!).bv ⦄ := by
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
termination_by 8 - j.val
decreasing_by scalar_decr_tac

@[step] theorem compress.spec (state : Array U32 8#usize) (block : Array U8 64#usize) :
    compress state block ⦃ r => words r = Spec.Sha256.compress (words state) (bytes block) ⦄ := by
  unfold compress
  step*
  step with compress_loop0.spec as ⟨ v, hv ⟩
  step with compress_loop1.spec as ⟨ r, hr ⟩
  have hv' : (List.range 64).foldl (fun v t => Spec.Sha256.round v Spec.Sha256.K[t]! (Spec.Sha256.schedule (bytes block))[t]!) (words state) = words v := by
    rw [hv, rounds, List.range_eq_range', w_post]
  simp only [Spec.Sha256.compress]
  rw [hv']
  apply list_ext_getElem! (n := 8) (by simp [words]) (by simp [words])
  intro k hk
  rw [words_getElem! _ _ (by scalar_tac), hr k hk]
  simp [words, hk]

/-! ### Helpers shared with the other proofs -/

theorem getElem!_append' {α} [Inhabited α] (A B : List α) (j : Nat) :
    (A ++ B)[j]! = if j < A.length then A[j]! else B[j - A.length]! := by
  split
  · simp [List.getElem?_append_left (by assumption)]
  · rename_i h
    simp [List.getElem?_append_right (Nat.le_of_not_lt h)]

/-- The message as the spec sees it. -/
abbrev msgBytes (msg : Slice U8) : List Spec.Byte := msg.val.map (·.bv)

theorem bytes_getElem! {n : Usize} (b : Array U8 n) (k : Nat) (hk : k < n.val) :
    (bytes b)[k]! = (b.val[k]!).bv := by
  have : k < b.val.length := by simp [hk]
  simp [bytes, List.getElem?_eq_getElem this]

@[simp] theorem msgBytes_length (msg : Slice U8) : (msgBytes msg).length = msg.length := by
  simp [msgBytes, Slice.length]


end verissl.sha256
