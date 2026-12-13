import Verissl.Proofs.Poly1305Arith
import Verissl.Spec.X25519
open Aeneas Aeneas.Std Result

/-!
# X25519: field arithmetic

Field elements are five 51-bit limbs `[a₀, …, a₄]` worth
`lv = a₀ + 2⁵¹a₁ + 2¹⁰²a₂ + 2¹⁵³a₃ + 2²⁰⁴a₄`. These proofs show that the Rust addition,
subtraction, multiplication and reduction compute `lv` modulo p = 2²⁵⁵ − 19, that no `u64` or
`u128` operation overflows, and that the limb bounds each step assumes hold.
-/

namespace verissl.x25519
open Spec.X25519 (p)
open verissl.poly1305 (five index5)

/-- The value of five 51-bit limbs. -/
def lv : List U64 → Nat
  | [a, b, c, d, e] => a.val + 2^51 * b.val + 2^102 * c.val + 2^153 * d.val + 2^204 * e.val
  | _ => 0

theorem and_M51 (x : U64) : (x &&& M51).val = x.val % 2 ^ 51 := by
  rw [UScalar.val_and, show M51.val = 2 ^ 51 - 1 by simp [M51]]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem mask51 (x : Nat) : x &&& 2251799813685247 = x % 2 ^ 51 := Nat.and_two_pow_sub_one_eq_mod x 51

theorem mask51_128 : ((2251799813685247#u128 : U128)).val = 2251799813685247 := rfl

theorem M51_val : M51.val = 2251799813685247 := by simp [M51]

/-- The facts every limb goal below is reduced to before `scalar_tac`. -/
macro "limb51_omega" : tactic => `(tactic| (
  simp only [and_M51, Nat.shiftRight_eq_div_pow, U64.max, U64.numBits, U128.max, U128.numBits,
    UScalarTy.numBits, lv, Array.make_val, List.mem_cons, List.not_mem_nil, p, forall_eq_or_imp,
    IsEmpty.forall_iff, implies_true, and_true, List.getElem_cons_zero, List.getElem_cons_succ,
    List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, UScalar.cast_val_eq, UScalar.val_and, mask51_128, M51_val, mask51] at *
  try simp (disch := omega) only [Nat.mod_eq_of_lt]
  scalar_tac))

/-! ## Addition and subtraction -/

@[step] theorem fe_add.spec (a b : Array U64 5#usize) (ha : ∀ x ∈ a.val, x.val < 2^53)
    (hb : ∀ x ∈ b.val, x.val < 2^53) :
    fe_add a b ⦃ o => lv o.val = lv a.val + lv b.val ∧ ∀ x ∈ o.val, x.val < 2^54 ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, hav⟩ := five a
  obtain ⟨b0, b1, b2, b3, b4, hbv⟩ := five b
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 a a0 a1 a2 a3 a4 hav
  obtain ⟨f0, f1, f2, f3, f4⟩ := index5 b b0 b1 b2 b3 b4 hbv
  simp only [hav, hbv] at ha hb ⊢
  unfold fe_add
  simp only [e0, e1, e2, e3, e4, f0, f1, f2, f3, f4]
  step*
  all_goals limb51_omega

/-- 2p, limb by limb: the constants `fe_sub` adds before subtracting. -/
theorem two_p_limbs :
    4503599627370458 + 2^51 * 4503599627370494 + 2^102 * 4503599627370494 +
      2^153 * 4503599627370494 + 2^204 * 4503599627370494 = 2 * p := by
  unfold p; norm_num

@[step] theorem fe_sub.spec (a b : Array U64 5#usize) (ha : ∀ x ∈ a.val, x.val < 2^53)
    (hb : ∀ x ∈ b.val, x.val ≤ 4503599627370458) :
    fe_sub a b ⦃ o => lv o.val = lv a.val + 2 * p - lv b.val ∧ ∀ x ∈ o.val, x.val < 2^54 ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, hav⟩ := five a
  obtain ⟨b0, b1, b2, b3, b4, hbv⟩ := five b
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 a a0 a1 a2 a3 a4 hav
  obtain ⟨f0, f1, f2, f3, f4⟩ := index5 b b0 b1 b2 b3 b4 hbv
  simp only [hav, hbv] at ha hb ⊢
  unfold fe_sub
  simp only [e0, e1, e2, e3, e4, f0, f1, f2, f3, f4]
  step*
  all_goals limb51_omega

/-! ## Multiplication -/

theorem u64_to_u128 (a : U64) : (UScalar.cast UScalarTy.U128 a).val = a.val := by
  rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; scalar_tac

@[step] theorem dot5.spec (a : Array U64 5#usize) (b0 b1 b2 b3 b4 : U64)
    (ha : ∀ x ∈ a.val, x.val < 2^54) (hb0 : b0.val < 2^59) (hb1 : b1.val < 2^59)
    (hb2 : b2.val < 2^59) (hb3 : b3.val < 2^59) (hb4 : b4.val < 2^59) :
    dot5 a b0 b1 b2 b3 b4 ⦃ o =>
      o.val = (a.val[0]!).val * b0.val + (a.val[1]!).val * b1.val + (a.val[2]!).val * b2.val +
        (a.val[3]!).val * b3.val + (a.val[4]!).val * b4.val ∧ o.val < 2^116 ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, hav⟩ := five a
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 a a0 a1 a2 a3 a4 hav
  simp only [hav, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, IsEmpty.forall_iff,
    implies_true, and_true] at ha ⊢
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha
  have p0 : a0.val * b0.val < 2^113 := by scalar_tac +nonLin
  have p1 : a1.val * b1.val < 2^113 := by scalar_tac +nonLin
  have p2 : a2.val * b2.val < 2^113 := by scalar_tac +nonLin
  have p3 : a3.val * b3.val < 2^113 := by scalar_tac +nonLin
  have p4 : a4.val * b4.val < 2^113 := by scalar_tac +nonLin
  unfold dot5
  simp only [e0, e1, e2, e3, e4, lift, bind_ok]
  step*
  all_goals (simp only [u64_to_u128, List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some] at *; scalar_tac)

@[step] theorem carry.spec (d0 d1 d2 d3 d4 : U128) (hd0 : d0.val < 2^116) (hd1 : d1.val < 2^116)
    (hd2 : d2.val < 2^116) (hd3 : d3.val < 2^116) (hd4 : d4.val < 2^116) :
    carry d0 d1 d2 d3 d4 ⦃ o =>
      lv o.val % p = (d0.val + 2^51 * d1.val + 2^102 * d2.val + 2^153 * d3.val + 2^204 * d4.val) % p ∧
      ∀ x ∈ o.val, x.val < 2^52 ⦄ := by
  unfold carry
  step*
  all_goals (subst_vars; limb51_omega)

/-- Schoolbook multiplication of two five-limb numbers, with the products that reach 2²⁵⁵ or
beyond folded back as 19 times as much: the difference is a multiple of p. -/
theorem fold_identity (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    (a0 + 2^51 * a1 + 2^102 * a2 + 2^153 * a3 + 2^204 * a4) *
      (b0 + 2^51 * b1 + 2^102 * b2 + 2^153 * b3 + 2^204 * b4) =
      (a0 * b0 + a1 * (b4 * 19) + a2 * (b3 * 19) + a3 * (b2 * 19) + a4 * (b1 * 19)) +
      2^51 * (a0 * b1 + a1 * b0 + a2 * (b4 * 19) + a3 * (b3 * 19) + a4 * (b2 * 19)) +
      2^102 * (a0 * b2 + a1 * b1 + a2 * b0 + a3 * (b4 * 19) + a4 * (b3 * 19)) +
      2^153 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + a4 * (b4 * 19)) +
      2^204 * (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) +
      p * ((a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) + 2^51 * (a2 * b4 + a3 * b3 + a4 * b2) +
        2^102 * (a3 * b4 + a4 * b3) + 2^153 * (a4 * b4)) := by
  unfold p; ring

@[step] theorem fe_mul.spec (a b : Array U64 5#usize) (ha : ∀ x ∈ a.val, x.val < 2^54)
    (hb : ∀ x ∈ b.val, x.val < 2^54) :
    fe_mul a b ⦃ o => lv o.val % p = (lv a.val * lv b.val) % p ∧ ∀ x ∈ o.val, x.val < 2^52 ⦄ := by
  obtain ⟨b0, b1, b2, b3, b4, hbv⟩ := five b
  obtain ⟨a0, a1, a2, a3, a4, hav⟩ := five a
  have hb' := hb
  simp only [hbv, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, IsEmpty.forall_iff,
    implies_true, and_true] at hb'
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb'
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 b b0 b1 b2 b3 b4 hbv
  unfold fe_mul
  simp only [e0, e1, e2, e3, e4]
  step as ⟨ s1, hs1 ⟩
  step as ⟨ s2, hs2 ⟩
  step as ⟨ s3, hs3 ⟩
  step as ⟨ s4, hs4 ⟩
  step with dot5.spec a b0 s4 s3 s2 s1 ha (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) as ⟨ d0, hd0, hd0' ⟩
  step with dot5.spec a b1 b0 s4 s3 s2 ha (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) as ⟨ d1, hd1, hd1' ⟩
  step with dot5.spec a b2 b1 b0 s4 s3 ha (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) as ⟨ d2, hd2, hd2' ⟩
  step with dot5.spec a b3 b2 b1 b0 s4 ha (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) as ⟨ d3, hd3, hd3' ⟩
  step with dot5.spec a b4 b3 b2 b1 b0 ha (by scalar_tac) (by scalar_tac) (by scalar_tac)
    (by scalar_tac) (by scalar_tac) as ⟨ d4, hd4, hd4' ⟩
  step with carry.spec d0 d1 d2 d3 d4 hd0' hd1' hd2' hd3' hd4' as ⟨ o, ho, hob ⟩
  refine ⟨?_, hob⟩
  rw [ho, hd0, hd1, hd2, hd3, hd4, hs1, hs2, hs3, hs4, hav, hbv]
  simp only [lv, List.getElem!_cons_zero, List.getElem!_cons_succ]
  rw [fold_identity, Nat.add_mul_mod_self_left]

/-! ## Reduction -/

@[step] theorem carry_full.spec (h : Array U64 5#usize) (hh : ∀ x ∈ h.val, x.val < 2^54) :
    carry_full h ⦃ o => lv o.val % p = lv h.val % p ∧
      (o.val[0]!).val < 2^51 ∧ (o.val[1]!).val ≤ 2^51 ∧ (o.val[2]!).val < 2^51 ∧
      (o.val[3]!).val < 2^51 ∧ (o.val[4]!).val < 2^51 ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, hhv⟩ := five h
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 h a0 a1 a2 a3 a4 hhv
  simp only [hhv] at hh ⊢
  unfold carry_full
  simp only [e0, e1, e2, e3, e4]
  step*
  all_goals limb51_omega

@[step] theorem reduce_q.spec (h : Array U64 5#usize) (h0 : (h.val[0]!).val < 2^51)
    (h1 : (h.val[1]!).val ≤ 2^51) (h2 : (h.val[2]!).val < 2^51) (h3 : (h.val[3]!).val < 2^51)
    (h4 : (h.val[4]!).val < 2^51) :
    reduce_q h ⦃ q => q.val = (lv h.val + 19) / 2^255 ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, hhv⟩ := five h
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 h a0 a1 a2 a3 a4 hhv
  simp only [hhv] at h0 h1 h2 h3 h4 ⊢
  unfold reduce_q
  simp only [e0, e1, e2, e3, e4]
  step*
  all_goals limb51_omega

@[step] theorem sub_pq.spec (h : Array U64 5#usize) (q : U64) (hq : q.val ≤ 1)
    (h0 : (h.val[0]!).val < 2^51) (h1 : (h.val[1]!).val ≤ 2^51) (h2 : (h.val[2]!).val < 2^51)
    (h3 : (h.val[3]!).val < 2^51) (h4 : (h.val[4]!).val < 2^51) :
    sub_pq h q ⦃ o => lv o.val = (lv h.val + 19 * q.val) % 2^255 ∧ ∀ x ∈ o.val, x.val < 2^51 ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, hhv⟩ := five h
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 h a0 a1 a2 a3 a4 hhv
  simp only [hhv] at h0 h1 h2 h3 h4 ⊢
  unfold sub_pq
  simp only [e0, e1, e2, e3, e4]
  step*
  all_goals limb51_omega

@[step] theorem fe_reduce.spec (h : Array U64 5#usize) (hh : ∀ x ∈ h.val, x.val < 2^54) :
    fe_reduce h ⦃ o => lv o.val = lv h.val % p ∧ ∀ x ∈ o.val, x.val < 2^51 ⦄ := by
  unfold fe_reduce
  step with carry_full.spec as ⟨ c, hc, c0, c1, c2, c3, c4 ⟩
  step with reduce_q.spec as ⟨ q, hq ⟩
  have hlt : lv c.val < 2 * p := by
    obtain ⟨v0, v1, v2, v3, v4, hcv⟩ := five c
    simp only [hcv, lv, List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at c0 c1 c2 c3 c4 ⊢
    unfold p; omega
  step with sub_pq.spec c q (by rw [hq]; unfold p at hlt; omega) as ⟨ o, ho, hob ⟩
  refine ⟨?_, hob⟩
  rw [ho, hq, ← hc]
  unfold p at hlt ⊢
  rcases Nat.lt_or_ge (lv c.val) (2^255 - 19) with h | h
  · rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show (lv c.val + 19) / 2^255 = 1 by omega]; omega

/-! ## Swapping -/

theorem cswap_limb (x y m : U64) (hm : m.val = 0 ∨ m.val = 2^64 - 1) :
    x ^^^ (m &&& (x ^^^ y)) = (if m.val = 0 then x else y) ∧
      y ^^^ (m &&& (x ^^^ y)) = (if m.val = 0 then y else x) := by
  rcases hm with hm | hm
  · have hb : m.bv = 0 := BitVec.eq_of_toNat_eq (by simpa using hm)
    simp only [hm, ite_true, UScalar.eq_equiv_bv_eq, UScalar.bv_xor, UScalar.bv_and, hb]
    simp
  · have hb : m.bv = BitVec.allOnes 64 := BitVec.eq_of_toNat_eq (by simp [hm])
    simp only [show m.val ≠ 0 by omega, ite_false, UScalar.eq_equiv_bv_eq, UScalar.bv_xor,
      UScalar.bv_and, hb, BitVec.allOnes_and]
    constructor
    · rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · rw [BitVec.xor_comm x.bv, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

@[step] theorem fe_cswap.spec (swap : U64) (a b : Array U64 5#usize) (hs : swap.val = 0 ∨ swap.val = 1) :
    fe_cswap swap a b ⦃ r => r = if swap.val = 1 then (b, a) else (a, b) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, hav⟩ := five a
  obtain ⟨b0, b1, b2, b3, b4, hbv⟩ := five b
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 a a0 a1 a2 a3 a4 hav
  obtain ⟨f0, f1, f2, f3, f4⟩ := index5 b b0 b1 b2 b3 b4 hbv
  have hm := verissl.poly1305.wsub_mask swap hs
  have hm' : (core.num.U64.wrapping_sub 0#u64 swap).val = 0 ∨
      (core.num.U64.wrapping_sub 0#u64 swap).val = 2^64 - 1 := by
    rw [hm]; split <;> simp
  unfold fe_cswap
  simp only [e0, e1, e2, e3, e4, f0, f1, f2, f3, f4, lift, bind_ok, WP.spec_ok]
  simp only [(cswap_limb _ _ _ hm').1, (cswap_limb _ _ _ hm').2, hm]
  rcases hs with h | h
  · simp only [h, show (0 : Nat) ≠ 1 by omega, ite_false, ite_true]
    congr 1 <;> rw [Aeneas.Std.Array.eq_iff] <;> simp [hav, hbv]
  · simp only [h, one_ne_zero, ite_false, ite_true, show (2 : Nat) ^ 64 - 1 ≠ 0 by norm_num]
    congr 1 <;> rw [Aeneas.Std.Array.eq_iff] <;> simp [hav, hbv]

end verissl.x25519
