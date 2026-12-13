import Verissl.Proofs.X25519Field
import Verissl.Proofs.Poly1305
import Verissl.Proofs.Aead
open Aeneas Aeneas.Std Result

/-!
# X25519: decoding, encoding and inversion

Proofs for `fe_decode` (`decodeUCoordinate`), `fe_encode` (`encodeUCoordinate`) and `fe_invert`
(z^(p−2) by square-and-multiply, `Spec.X25519.powMod`).
-/

namespace verissl.x25519
open Spec Spec.X25519
open verissl.sha256 (bytes msgBytes list_ext_getElem!)
open verissl.poly1305 (five index5 leBytesToNum_lt byte_of_mod_pow u128_size u64_to_u128 u128_wadd)

/-! ## Decoding -/

theorem leBytesToNum_append_list (l₁ l₂ : List Spec.Byte) :
    leBytesToNum (l₁ ++ l₂) = leBytesToNum l₁ + 2 ^ (8 * l₁.length) * leBytesToNum l₂ := by
  induction l₁ with
  | nil => simp [leBytesToNum]
  | cons c l ih =>
    simp only [List.cons_append, leBytesToNum, ih, List.length_cons]
    rw [show 8 * (l.length + 1) = 8 + 8 * l.length by ring, pow_add]
    ring

theorem bytes_split (b : Array U8 32#usize) :
    leBytesToNum (bytes b) = leBytesToNum ((bytes b).take 16) +
      2 ^ 128 * leBytesToNum (((bytes b).drop 16).take 16) := by
  conv => lhs; rw [← List.take_append_drop 16 (bytes b)]
  rw [leBytesToNum_append_list, List.take_of_length_le (l := (bytes b).drop 16) (by simp [bytes])]
  simp [bytes]

theorem decode_nat (lo hi : Nat) (hlo : lo < 2 ^ 128) :
    lo % 2^51 + 2^51 * (lo / 2^51 % 2^51) + 2^102 * ((lo / 2^102 + hi * 2^26 % 2^128) % 2^51) +
      2^153 * (hi / 2^25 % 2^51) + 2^204 * (hi / 2^76 % 2^51) = (lo + 2^128 * hi) % 2^255 := by
  omega

theorem u128_to_u64_small (x : U128) (h : x.val < 2 ^ 64) : (UScalar.cast UScalarTy.U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega

@[step] theorem fe_decode.spec (b : Array U8 32#usize) :
    fe_decode b ⦃ o => lv o.val = leBytesToNum (bytes b) % 2 ^ 255 ∧ ∀ x ∈ o.val, x.val < 2^51 ⦄ := by
  have hks : msgBytes (Array.to_slice b) = bytes b := by simp [msgBytes, bytes, Array.to_slice]
  unfold fe_decode
  simp only [lift, bind_ok]
  step with poly1305.load_le.spec as ⟨ lo, hlo ⟩
  step with poly1305.load_le.spec as ⟨ hi, hhi ⟩
  simp only [hks, List.drop_zero] at hlo hhi
  have hsplit := bytes_split b
  rw [← hlo, ← hhi] at hsplit
  rw [hsplit]
  have hlo' : lo.val < 2 ^ 128 := by scalar_tac
  have hhi' : hi.val < 2 ^ 128 := by scalar_tac
  step as ⟨ t1, ht1, _ ⟩
  step as ⟨ t2, ht2, _ ⟩
  step as ⟨ t3, ht3, _ ⟩
  have ht3' : t3.val = hi.val * 2 ^ 26 % 2 ^ 128 := by rw [ht3, Nat.shiftLeft_eq, u128_size]
  step as ⟨ t4, ht4 ⟩
  step as ⟨ t5, ht5, _ ⟩
  step as ⟨ t6, ht6, _ ⟩
  simp only [Array.make_val, lv, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
    IsEmpty.forall_iff, implies_true, and_true]
  have m (x : U128) : (x &&& 2251799813685247#u128).val = x.val % 2 ^ 51 := by
    rw [UScalar.val_and, mask51_128, mask51]
  have c (x : U128) : (UScalar.cast UScalarTy.U64 (x &&& 2251799813685247#u128)).val = x.val % 2 ^ 51 := by
    rw [u128_to_u64_small _ (by rw [m]; omega), m]
  simp only [c, ht1, ht2, ht4, ht3', ht5, ht6, Nat.shiftRight_eq_div_pow]
  refine ⟨decode_nat _ _ hlo', ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## Encoding -/

theorem fe_encode_loop.spec (lo hi : U128) (out : Array U8 32#usize) (i : Usize) (hi16 : i.val ≤ 16)
    (hinv : ∀ k < i.val, (out.val[k]!).val = lo.val / 2 ^ (8 * k) % 256 ∧
      (out.val[16 + k]!).val = hi.val / 2 ^ (8 * k) % 256) :
    fe_encode_loop lo hi out i ⦃ r => ∀ k < 16, (r.val[k]!).val = lo.val / 2 ^ (8 * k) % 256 ∧
      (r.val[16 + k]!).val = hi.val / 2 ^ (8 * k) % 256 ⦄ := by
  unfold fe_encode_loop
  split
  · step*
    intro k hk
    by_cases hki : k = i.val
    · subst hki
      simp_lists [*]
      simp [UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow, *]
    · have := hinv k (by omega)
      simp_lists [*]
      simp_lists at this
      exact this
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 16 - i.val
decreasing_by scalar_decr_tac

@[step] theorem fe_encode.spec (h : Array U64 5#usize) (hh : ∀ x ∈ h.val, x.val < 2^54) :
    fe_encode h ⦃ o => bytes o = encodeUCoordinate (lv h.val) ⦄ := by
  unfold fe_encode
  step with fe_reduce.spec as ⟨ r, hr, hrb ⟩
  obtain ⟨a0, a1, a2, a3, a4, hav⟩ := five r
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 r a0 a1 a2 a3 a4 hav
  simp only [e0, e1, e2, e3, e4, lift, bind_ok]
  step as ⟨ s1, hs1, _ ⟩
  step as ⟨ s2, hs2, _ ⟩
  step as ⟨ s3, hs3, _ ⟩
  step as ⟨ s4, hs4, _ ⟩
  step as ⟨ s5, hs5, _ ⟩
  simp only [hav, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, IsEmpty.forall_iff,
    implies_true, and_true] at hrb
  obtain ⟨b0, b1, b2, b3, b4⟩ := hrb
  set lo := core.num.U128.wrapping_add (core.num.U128.wrapping_add (UScalar.cast UScalarTy.U128 a0) s1) s2
  set hi := core.num.U128.wrapping_add (core.num.U128.wrapping_add (UScalar.cast UScalarTy.U128 s3) s4) s5
  have hN : lv r.val = lo.val + 2 ^ 128 * hi.val ∧ lo.val < 2 ^ 128 := by
    simp only [lo, hi, u128_wadd, u64_to_u128, hs1, hs2, hs4, hs5, Nat.shiftLeft_eq, u128_size,
      hav, lv]
    rw [hs3, u64_to_u128] at *
    simp only [u64_to_u128, Nat.shiftRight_eq_div_pow] at *
    omega
  step with fe_encode_loop.spec lo hi _ 0#usize (by simp) (by simp) as ⟨ o, ho ⟩
  apply list_ext_getElem! (n := 32) (by simp [bytes]) (by simp [encodeUCoordinate])
  intro k hk
  rw [verissl.aead.bytes_getElem! o k (by simpa using hk)]
  simp only [encodeUCoordinate, List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk, Option.map_some, Option.getD_some]
  rw [← List.getElem!_eq_getElem?_getD, ← hr, hN.1]
  apply BitVec.eq_of_toNat_eq
  simp only [UScalar.bv_toNat, BitVec.toNat_ofNat]
  rw [show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [pow_mul]; rfl]
  have hlo := hN.2
  by_cases hk16 : k < 16
  · rw [(ho k hk16).1, show (2 : Nat) ^ 8 = 256 from rfl]
    have := byte_of_mod_pow (lo.val + 2 ^ 128 * hi.val) 128 k (by omega)
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo] at this
    rw [this]
  · obtain ⟨j, rfl, hj⟩ : ∃ j, k = 16 + j ∧ j < 16 := ⟨k - 16, by omega, by omega⟩
    rw [(ho j hj).2, show (2 : Nat) ^ 8 = 256 from rfl, show 8 * (16 + j) = 128 + 8 * j by ring,
      pow_add, ← Nat.div_div_eq_div_mul,
      show (lo.val + 2 ^ 128 * hi.val) / 2 ^ 128 = hi.val by
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]]

/-! ## Inversion -/

/-- The bits of the constant table `P_MINUS_2` are the bits of p − 2 (checked by the kernel). -/
theorem pbits : ∀ j < 255, ((P_MINUS_2.val[j / 8]!).val >>> (j % 8)) &&& 1 =
    if (p - 2).testBit j then 1 else 0 := by
  unfold P_MINUS_2
  decide +kernel

/-- One square-and-multiply step of `powMod` for exponent p − 2 and base Z. -/
abbrev invStep (Z : Nat) (r j : Nat) : Nat :=
  let r := r * r % p
  if (p - 2).testBit j then r * Z % p else r

theorem fe_invert_loop.spec (z r : Array U64 5#usize) (i : Usize)
    (hz : ∀ x ∈ z.val, x.val < 2^54) (hr : ∀ x ∈ r.val, x.val < 2^51 + 2^21) (hi : i.val ≤ 255)
    (hinv : (List.range i.val).reverse.foldl (invStep (lv z.val % p)) (lv r.val % p) =
      powMod (lv z.val % p) (p - 2) 255) :
    fe_invert_loop z r i ⦃ o => lv o.val % p = powMod (lv z.val % p) (p - 2) 255 ∧
      ∀ x ∈ o.val, x.val < 2^51 + 2^21 ⦄ := by
  have hr54 : ∀ x ∈ r.val, x.val < 2^54 := fun x hx => by have := hr x hx; omega
  unfold fe_invert_loop
  split
  · step as ⟨ i1, hi1 ⟩
    have hdec : i1.val < i.val := by scalar_tac
    have hrange : (List.range i.val).reverse = i1.val :: (List.range i1.val).reverse := by
      rw [show i.val = i1.val + 1 by scalar_tac, List.range_succ, List.reverse_append]; rfl
    rw [hrange, List.foldl_cons] at hinv
    step with fe_mul.spec r r hr54 hr54 as ⟨ r1, hr1, hr1b ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ i4, hi4 ⟩
    step as ⟨ i5, hi5, _ ⟩
    simp only [lift, bind_ok]
    have hbit := pbits i1.val (by scalar_tac)
    have e3 : i3.val = (P_MINUS_2.val[i1.val / 8]!).val := by
      rw [hi3, ← hi2, getElem!_pos _ _ (by simp; scalar_tac)]
    have hv : (i5 &&& 1#u8).val = if (p - 2).testBit i1.val then 1 else 0 := by
      rw [UScalar.val_and, hi5, e3, hi4, ← hbit]; rfl
    have hsq : lv r1.val % p = lv r.val % p * (lv r.val % p) % p := by rw [hr1, Nat.mul_mod]
    have hr1b' : ∀ x ∈ r1.val, x.val < 2^54 := fun x hx => by have := hr1b x hx; omega
    split
    · rename_i h
      have hb : (p - 2).testBit i1.val = true := by
        rw [h] at hv; split at hv <;> simp_all
      step with fe_mul.spec r1 z hr1b' hz as ⟨ r2, hr2, hr2b ⟩
      step with fe_invert_loop.spec z r2 i1 hz hr2b (by scalar_tac) (by
        rw [← hinv]; simp only [invStep, hb, ite_true]; congr 1; rw [hr2, Nat.mul_mod, hsq])
        as ⟨ o, ho, hob ⟩
      exact ⟨ho, hob⟩
    · rename_i h
      have hb : (p - 2).testBit i1.val = false := by
        cases hbt : (p - 2).testBit i1.val
        · rfl
        · simp only [hbt, ite_true] at hv
          exact absurd (UScalar.eq_of_val_eq (by rw [hv]; rfl)) h
      step with fe_invert_loop.spec z r1 i1 hz hr1b (by scalar_tac) (by
        rw [← hinv]; simp only [invStep, hb, Bool.false_eq_true, ite_false]; congr 1) as ⟨ o, ho, hob ⟩
      exact ⟨ho, hob⟩
  · simp only [WP.spec_ok]
    have : i.val = 0 := by scalar_tac
    rw [this] at hinv
    exact ⟨hinv, hr⟩
termination_by i.val
decreasing_by all_goals assumption

@[step] theorem fe_invert.spec (z : Array U64 5#usize) (hz : ∀ x ∈ z.val, x.val < 2^54) :
    fe_invert z ⦃ o => lv o.val % p = powMod (lv z.val % p) (p - 2) 255 ∧
      ∀ x ∈ o.val, x.val < 2^51 + 2^21 ⦄ := by
  unfold fe_invert
  have h1 : lv (Array.make 5#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64]).val % p = 1 := by
    simp [lv, p]
  step with fe_invert_loop.spec z (Array.make 5#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64]) 255#usize
    hz (by simp) (by simp) (by rw [h1]; rfl) as ⟨ o, ho, hob ⟩
  exact ⟨ho, hob⟩

end verissl.x25519
