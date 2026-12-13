import Verissl.Proofs.Sha256
import Verissl.Spec.Chacha20
open Aeneas Aeneas.Std Result

/-!
# ChaCha20: the block function

Proofs that the Aeneas translation of the quarter round, `inner_block`, the initial state and the
block function in `src/chacha20.rs` compute the functions of the same names in
`Verissl.Spec.Chacha20`.
-/

namespace verissl.chacha20
open Spec Spec.Chacha20
open verissl.sha256 (words bytes msgBytes wadd_bv list_ext_getElem! words_getElem! pack_be
  byte_of_shr flatMap4_getElem! flatMap4_length)

theorem rotl_bv (x n : U32) : (core.num.U32.rotate_left x n).bv = x.bv.rotateLeft n.val := rfl

@[step] theorem quarter_round.spec (a b c d : U32) :
    quarter_round a b c d ⦃ r =>
      (r.1.bv, r.2.1.bv, r.2.2.1.bv, r.2.2.2.bv) = Chacha20.quarterRound a.bv b.bv c.bv d.bv ⦄ := by
  unfold quarter_round Chacha20.quarterRound ROTL
  step*
  subst_vars
  simp [rotl_bv, i_post1, i1_post1, i2_post1, i3_post1]

theorem words_get (s : Array U32 16#usize) (k : Nat) (hk : k < 16) :
    (words s)[k]! = (s.val[k]'(by simp; omega)).bv := by
  simp [words, List.getElem?_eq_getElem (show k < s.val.length by simp; omega)]

@[step] theorem qr.spec (s : Array U32 16#usize) (x y z w : Usize)
    (hx : x.val < 16) (hy : y.val < 16) (hz : z.val < 16) (hw : w.val < 16) :
    qr s x y z w ⦃ r => words r = QUARTERROUND (words s) x.val y.val z.val w.val ⦄ := by
  unfold qr
  step*
  subst_vars
  simp only [QUARTERROUND, words_get s _ hx, words_get s _ hy, words_get s _ hz, words_get s _ hw]
  rw [← a_post]
  simp [words, List.map_set]

@[step] theorem inner_block.spec (s : Array U32 16#usize) :
    inner_block s ⦃ r => words r = innerBlock (words s) ⦄ := by
  unfold inner_block
  step*
  simp only [innerBlock, *]

/-! ## Reading the key and nonce -/

theorem msgBytes_get (b : Slice U8) (i : Nat) (h : i < b.val.length) :
    (b.val[i]).bv = (msgBytes b)[i]! := by
  simp [msgBytes, List.getElem?_eq_getElem h]

@[step] theorem le_word.spec (b : Slice U8) (i : Usize) (hi : 4 * i.val + 3 < b.length) :
    le_word b i ⦃ r => r.bv = wordLEAt (msgBytes b) i.val ⦄ := by
  unfold le_word
  step*
  simp only [UScalar.bv_or, *, UScalar.cast_bv_eq, msgBytes_get, wordLEAt, wordLE]
  exact pack_be _ _ _ _

theorem to_slice_msgBytes {n : Usize} (a : Array U8 n) : msgBytes (Array.to_slice a) = bytes a := by
  simp [msgBytes, bytes, Array.to_slice]

theorem initState_length (key : List Spec.Byte) (counter : Word) (nonce : List Spec.Byte) :
    (initState key counter nonce).length = 16 := by
  simp [initState]

@[step] theorem init_state.spec (key : Array U8 32#usize) (counter : U32) (nonce : Array U8 12#usize) :
    init_state key counter nonce ⦃ r => words r = initState (bytes key) counter.bv (bytes nonce) ⦄ := by
  unfold init_state
  simp only [lift]
  step*
  simp only [to_slice_msgBytes] at *
  simp only [words, Array.make_val, List.map_cons, List.map_nil, *]
  rfl

/-! ## The block function -/

theorem rounds_succ (s : List Word) (i : Nat) :
    (List.range (i + 1)).foldl (fun s _ => innerBlock s) s =
      innerBlock ((List.range i).foldl (fun s _ => innerBlock s) s) := by
  simp [List.range_succ, List.foldl_append]

theorem block_loop0.spec (init s : Array U32 16#usize) (i : Usize) (hi : i.val ≤ 10)
    (hs : words s = (List.range i.val).foldl (fun s _ => innerBlock s) (words init)) :
    block_loop0 s i ⦃ r => words r = (List.range 10).foldl (fun s _ => innerBlock s) (words init) ⦄ := by
  unfold block_loop0
  split
  · step as ⟨ s1, hs1 ⟩
    step as ⟨ i1, hi1 ⟩
    step with block_loop0.spec init s1 i1 (by scalar_tac) (by rw [hi1, rounds_succ, ← hs, hs1])
    exact r_post
  · simp only [WP.spec_ok]
    rw [hs, show i.val = 10 by scalar_tac]
termination_by 10 - i.val
decreasing_by scalar_decr_tac

@[simp] theorem wordToLE_length (w : Word) : (wordToLE w).length = 4 := rfl

/-- The serialized output of the block function, before it is compared to the spec. -/
abbrev serialSpec (init s : Array U32 16#usize) : List Spec.Byte :=
  (List.zipWith (· + ·) (words init) (words s)).flatMap wordToLE

theorem zipWith_get {α β γ} [Inhabited α] [Inhabited β] [Inhabited γ] (f : α → β → γ)
    (l₁ : List α) (l₂ : List β) (j : Nat) (h₁ : j < l₁.length) (h₂ : j < l₂.length) :
    (List.zipWith f l₁ l₂)[j]! = f l₁[j]! l₂[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem h₂]

theorem serial_byte (init s : Array U32 16#usize) (j b : Nat) (hj : j < 16) (hb : b < 4) :
    (serialSpec init s)[4 * j + b]! = (wordToLE ((s.val[j]!).bv + (init.val[j]!).bv))[b]! := by
  rw [serialSpec, flatMap4_getElem! wordToLE wordToLE_length _ _ _ (by simp [words]; omega) hb,
    zipWith_get _ _ _ _ (by simp [words]; omega) (by simp [words]; omega),
    words_getElem! _ _ (by simpa using hj), words_getElem! _ _ (by simpa using hj), BitVec.add_comm]

theorem block_loop1.spec (init s : Array U32 16#usize) (out : Array U8 64#usize) (j : Usize)
    (hj : j.val ≤ 16) (hinv : ∀ k < 4 * j.val, (out.val[k]!).bv = (serialSpec init s)[k]!) :
    block_loop1 init s out j ⦃ r => ∀ k < 64, (r.val[k]!).bv = (serialSpec init s)[k]! ⦄ := by
  unfold block_loop1
  split
  · step*
    intro k hk
    by_cases hlt : k < 4 * j.val
    · have := hinv k hlt
      simp_lists [*] at this ⊢
      exact this
    · obtain ⟨b, rfl, hb⟩ : ∃ b, k = 4 * j.val + b ∧ b < 4 := ⟨k - 4 * j.val, by omega, by scalar_tac⟩
      rw [serial_byte _ _ _ _ (by scalar_tac) hb]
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
termination_by 16 - j.val
decreasing_by scalar_decr_tac

@[step] theorem block.spec (key : Array U8 32#usize) (counter : U32) (nonce : Array U8 12#usize) :
    block key counter nonce ⦃ r => bytes r = Chacha20.block (bytes key) counter.bv (bytes nonce) ⦄ := by
  unfold block
  step with init_state.spec as ⟨ init, hinit ⟩
  step with block_loop0.spec init init 0#usize (by simp) (by simp) as ⟨ s, hs ⟩
  step with block_loop1.spec init s _ 0#usize (by simp) (by simp) as ⟨ r, hr ⟩
  have hser : serialSpec init s = Chacha20.block (bytes key) counter.bv (bytes nonce) := by
    rw [Chacha20.block]
    simp only [← hinit, ← hs]
  rw [← hser]
  apply list_ext_getElem! (n := 64) (by simp [bytes])
    (by simp [serialSpec, flatMap4_length wordToLE wordToLE_length, words])
  intro k hk
  rw [← hr k hk]
  simp [bytes, List.getElem?_eq_getElem (show k < r.val.length by simp; omega)]

end verissl.chacha20
