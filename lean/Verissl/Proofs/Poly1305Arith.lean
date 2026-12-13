import Verissl.Extracted.Funs
import Verissl.Spec.Poly1305
open Aeneas Aeneas.Std Result

/-!
# Poly1305: limb arithmetic

The accumulator is five 26-bit limbs `[a₀, …, a₄]` worth `lv = a₀ + 2²⁶a₁ + 2⁵²a₂ + 2⁷⁸a₃ + 2¹⁰⁴a₄`.
These proofs show that the Rust multiplication and final reduction compute `lv` modulo
p = 2¹³⁰ − 5, that no `u64` operation overflows, and that the limb bounds each step assumes hold.
-/

namespace verissl.poly1305
open Spec.Poly1305 (p)

/-- The value of five limbs. -/
def lv : List U64 → Nat
  | [a, b, c, d, e] => a.val + 2^26 * b.val + 2^52 * c.val + 2^78 * d.val + 2^104 * e.val
  | _ => 0

theorem five (h : Array U64 5#usize) : ∃ a b c d e, h.val = [a, b, c, d, e] := by
  have hl : h.val.length = 5 := by simp
  generalize h.val = l at hl ⊢
  match l, hl with
  | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩

theorem and_M26 (x : U64) : (x &&& M26).val = x.val % 2 ^ 26 := by
  rw [UScalar.val_and, show M26.val = 2 ^ 26 - 1 by simp [M26]]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- The facts every goal below is reduced to before `omega`. -/
macro "limb_omega" : tactic => `(tactic| (
  simp only [and_M26, Nat.shiftRight_eq_div_pow, U64.max, U64.numBits, UScalarTy.numBits, lv,
    Array.make_val, List.mem_cons, List.not_mem_nil, p, forall_eq_or_imp, IsEmpty.forall_iff,
    implies_true, and_true, List.getElem_cons_zero, List.getElem_cons_succ,
    List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at *
  scalar_tac))

/-- Widening a `u64` to `u128` keeps its value. -/
theorem u64_to_u128 (a : U64) : (UScalar.cast UScalarTy.U128 a).val = a.val := by
  rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; scalar_tac

/-! ## Multiplication -/

@[step] theorem dot5.spec (h : Array U64 5#usize) (b0 b1 b2 b3 b4 : U64)
    (hh : ∀ x ∈ h.val, x.val < 2^28) (hb0 : b0.val < 2^29) (hb1 : b1.val < 2^29)
    (hb2 : b2.val < 2^29) (hb3 : b3.val < 2^29) (hb4 : b4.val < 2^29) :
    dot5 h b0 b1 b2 b3 b4 ⦃ o =>
      o.val = (h.val[0]!).val * b0.val + (h.val[1]!).val * b1.val + (h.val[2]!).val * b2.val +
        (h.val[3]!).val * b3.val + (h.val[4]!).val * b4.val ∧ o.val < 2^60 ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, ha⟩ := five h
  simp only [ha, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, IsEmpty.forall_iff,
    implies_true, and_true] at hh
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := hh
  have p0 : a0.val * b0.val < 2^57 := by scalar_tac +nonLin
  have p1 : a1.val * b1.val < 2^57 := by scalar_tac +nonLin
  have p2 : a2.val * b2.val < 2^57 := by scalar_tac +nonLin
  have p3 : a3.val * b3.val < 2^57 := by scalar_tac +nonLin
  have p4 : a4.val * b4.val < 2^57 := by scalar_tac +nonLin
  unfold dot5
  step*
  all_goals (simp only [ha, List.getElem_cons_zero, List.getElem_cons_succ,
    List.getElem!_cons_zero, List.getElem!_cons_succ] at *; subst_vars; scalar_tac)

@[step] theorem carry.spec (d0 d1 d2 d3 d4 : U64) (hd0 : d0.val < 2^61) (hd1 : d1.val < 2^61)
    (hd2 : d2.val < 2^61) (hd3 : d3.val < 2^61) (hd4 : d4.val < 2^61) :
    carry d0 d1 d2 d3 d4 ⦃ o =>
      lv o.val % p = (d0.val + 2^26 * d1.val + 2^52 * d2.val + 2^78 * d3.val + 2^104 * d4.val) % p ∧
      ∀ x ∈ o.val, x.val < 2^27 ⦄ := by
  unfold carry
  step*
  all_goals limb_omega

/-- Schoolbook multiplication of two five-limb numbers, with the products that reach 2¹³⁰ or
beyond folded back as 5 times as much: the difference is a multiple of p. -/
theorem fold_identity (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    (a0 + 2^26 * a1 + 2^52 * a2 + 2^78 * a3 + 2^104 * a4) *
      (b0 + 2^26 * b1 + 2^52 * b2 + 2^78 * b3 + 2^104 * b4) =
      (a0 * b0 + a1 * (b4 * 5) + a2 * (b3 * 5) + a3 * (b2 * 5) + a4 * (b1 * 5)) +
      2^26 * (a0 * b1 + a1 * b0 + a2 * (b4 * 5) + a3 * (b3 * 5) + a4 * (b2 * 5)) +
      2^52 * (a0 * b2 + a1 * b1 + a2 * b0 + a3 * (b4 * 5) + a4 * (b3 * 5)) +
      2^78 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * (b4 * 5)) +
      2^104 * (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) +
      p * ((a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) + 2^26 * (a2 * b4 + a3 * b3 + a4 * b2) +
        2^52 * (a3 * b4 + a4 * b3) + 2^78 * (a4 * b4)) := by
  unfold p; ring

theorem index5 (r : Array U64 5#usize) (b0 b1 b2 b3 b4 : U64) (hrv : r.val = [b0, b1, b2, b3, b4]) :
    Array.index_usize r 0#usize = ok b0 ∧ Array.index_usize r 1#usize = ok b1 ∧
    Array.index_usize r 2#usize = ok b2 ∧ Array.index_usize r 3#usize = ok b3 ∧
    Array.index_usize r 4#usize = ok b4 := by
  simp only [Array.index_usize, Array.getElem?_Usize_eq, hrv]
  simp

@[step] theorem mul.spec (h r : Array U64 5#usize) (hh : ∀ x ∈ h.val, x.val < 2^28)
    (hr : ∀ x ∈ r.val, x.val < 2^26) :
    mul h r ⦃ o => lv o.val % p = (lv h.val * lv r.val) % p ∧ ∀ x ∈ o.val, x.val < 2^27 ⦄ := by
  obtain ⟨b0, b1, b2, b3, b4, hrv⟩ := five r
  obtain ⟨a0, a1, a2, a3, a4, hhv⟩ := five h
  have hr' := hr
  simp only [hrv, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, IsEmpty.forall_iff,
    implies_true, and_true] at hr'
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hr'
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 r b0 b1 b2 b3 b4 hrv
  unfold mul
  simp only [e0, e1, e2, e3, e4]
  step as ⟨ s1, hs1 ⟩
  step as ⟨ s2, hs2 ⟩
  step as ⟨ s3, hs3 ⟩
  step as ⟨ s4, hs4 ⟩
  step with dot5.spec h b0 s4 s3 s2 s1 hh (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) as ⟨ d0, hd0, hd0' ⟩
  step with dot5.spec h b1 b0 s4 s3 s2 hh (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) as ⟨ d1, hd1, hd1' ⟩
  step with dot5.spec h b2 b1 b0 s4 s3 hh (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) as ⟨ d2, hd2, hd2' ⟩
  step with dot5.spec h b3 b2 b1 b0 s4 hh (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) as ⟨ d3, hd3, hd3' ⟩
  step with dot5.spec h b4 b3 b2 b1 b0 hh (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) as ⟨ d4, hd4, hd4' ⟩
  step with carry.spec d0 d1 d2 d3 d4 (by omega) (by omega) (by omega) (by omega) (by omega)
    as ⟨ o, ho, hob ⟩
  refine ⟨?_, hob⟩
  rw [ho, hd0, hd1, hd2, hd3, hd4, hs1, hs2, hs3, hs4, hhv, hrv]
  simp only [lv, List.getElem!_cons_zero, List.getElem!_cons_succ]
  rw [fold_identity, Nat.add_mul_mod_self_left]

/-! ## Final reduction -/

@[step] theorem carry_full.spec (h : Array U64 5#usize) (hh : ∀ x ∈ h.val, x.val < 2^27) :
    carry_full h ⦃ o => lv o.val % p = lv h.val % p ∧
      (o.val[0]!).val < 2^26 ∧ (o.val[1]!).val ≤ 2^26 ∧ (o.val[2]!).val < 2^26 ∧
      (o.val[3]!).val < 2^26 ∧ (o.val[4]!).val < 2^26 ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, hhv⟩ := five h
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 h a0 a1 a2 a3 a4 hhv
  simp only [hhv] at hh ⊢
  unfold carry_full
  simp only [e0, e1, e2, e3, e4]
  step*
  all_goals limb_omega

@[step] theorem add5.spec (h : Array U64 5#usize) (h0 : (h.val[0]!).val < 2^26)
    (h1 : (h.val[1]!).val ≤ 2^26) (h2 : (h.val[2]!).val < 2^26) (h3 : (h.val[3]!).val < 2^26)
    (h4 : (h.val[4]!).val < 2^26) :
    add5 h ⦃ o => lv o.val = lv h.val + 5 ∧ (o.val[0]!).val < 2^26 ∧ (o.val[1]!).val < 2^26 ∧
      (o.val[2]!).val < 2^26 ∧ (o.val[3]!).val < 2^26 ∧ (o.val[4]!).val < 2^27 ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, hhv⟩ := five h
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 h a0 a1 a2 a3 a4 hhv
  simp only [hhv] at h0 h1 h2 h3 h4 ⊢
  unfold add5
  simp only [e0, e1, e2, e3, e4]
  step*
  all_goals limb_omega

theorem select_limb (x y m : U64) (hm : m.val = 0 ∨ m.val = 2^64 - 1) :
    ((x &&& ~~~m) ||| (y &&& m)) = if m.val = 0 then x else y := by
  rcases hm with hm | hm
  · have hb : m.bv = 0 := BitVec.eq_of_toNat_eq (by simpa using hm)
    rw [if_pos hm, UScalar.eq_equiv_bv_eq]
    simp [hb]
  · have hb : m.bv = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq (by simp [hm])
    rw [if_neg (by omega), UScalar.eq_equiv_bv_eq]
    simp [hb]

@[step] theorem select.spec (a b : Array U64 5#usize) (m : U64) (hm : m.val = 0 ∨ m.val = 2^64 - 1) :
    select a b m ⦃ o => o.val = if m.val = 0 then a.val else b.val ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, hav⟩ := five a
  obtain ⟨b0, b1, b2, b3, b4, hbv⟩ := five b
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 a a0 a1 a2 a3 a4 hav
  obtain ⟨f0, f1, f2, f3, f4⟩ := index5 b b0 b1 b2 b3 b4 hbv
  unfold select
  simp only [e0, e1, e2, e3, e4, f0, f1, f2, f3, f4, lift, bind_ok]
  simp only [WP.spec_ok, Array.make_val, select_limb _ _ _ hm, hav, hbv]
  split <;> rfl

theorem wsub_mask (t : U64) (ht : t.val = 0 ∨ t.val = 1) :
    (core.num.U64.wrapping_sub 0#u64 t).val = if t.val = 0 then 0 else 2^64 - 1 := by
  rcases ht with h | h <;> simp [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, h, U64.size,
    U64.numBits, UScalarTy.numBits]

theorem lv_lt (l : List U64) (a0 a1 a2 a3 a4 : U64) (hl : l = [a0, a1, a2, a3, a4])
    (h0 : a0.val < 2^26) (h1 : a1.val ≤ 2^26) (h2 : a2.val < 2^26) (h3 : a3.val < 2^26)
    (h4 : a4.val < 2^26) : lv l < 2 * p := by
  subst hl; simp only [lv, p]; omega

@[step] theorem finalize.spec (h : Array U64 5#usize) (hh : ∀ x ∈ h.val, x.val < 2^27) :
    finalize h ⦃ o => lv o.val = lv h.val % p ⦄ := by
  unfold finalize
  step with carry_full.spec as ⟨ c, hc, c0, c1, c2, c3, c4 ⟩
  step with add5.spec as ⟨ g, hg, g0, g1, g2, g3, g4 ⟩
  obtain ⟨u0, u1, u2, u3, u4, huv⟩ := five g
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 g u0 u1 u2 u3 u4 huv
  simp only [e0, e1, e2, e3, e4, lift]
  step as ⟨ t, ht ⟩
  have hu4 : u4.val < 2^27 := by simpa [huv] using g4
  have ht' : t.val = 0 ∨ t.val = 1 := by
    simp only [Nat.shiftRight_eq_div_pow] at ht; omega
  step with select.spec as ⟨ o, ho ⟩
  · rw [wsub_mask t ht']; split <;> simp
  obtain ⟨v0, v1, v2, v3, v4, hcv⟩ := five c
  simp only [hcv, List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at c0 c1 c2 c3 c4 hc hg
  simp only [huv, List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some] at hg g0 g1 g2 g3
  rw [ho, wsub_mask t ht', hcv]
  rcases ht' with h0 | h1
  · simp only [h0, ite_true]
    simp only [Nat.shiftRight_eq_div_pow, lv, p] at ht hg hc ⊢
    omega
  · simp only [h1, one_ne_zero, ite_false]
    rw [if_neg (by norm_num), Array.make_val]
    simp only [Nat.shiftRight_eq_div_pow, lv, and_M26, p] at ht hg hc ⊢
    omega

end verissl.poly1305
