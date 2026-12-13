import Verissl.Proofs.X25519Codec

/-!
# X25519: the ladder

Proofs that the Aeneas translation of `ladder_step` and `x25519` in `src/x25519.rs` computes
`Spec.X25519.x25519`. Each field element is tracked by its value modulo p, which is what the spec
computes; the limb bounds each operation needs are carried along.
-/

open Aeneas Aeneas.Std Result

namespace verissl.x25519
open Spec Spec.X25519
open verissl.sha256 (bytes msgBytes list_ext_getElem!)
open verissl.poly1305 (five index5)

/-- The bound every ladder value keeps: what `fe_mul` produces. -/
abbrev Bnd (a : Array U64 5#usize) : Prop := ∀ x ∈ a.val, x.val < 2^51 + 2^21

theorem lv_le_2p (a : Array U64 5#usize) (h : ∀ x ∈ a.val, x.val ≤ 4503599627370458) :
    lv a.val ≤ 2 * p := by
  obtain ⟨a0, a1, a2, a3, a4, hav⟩ := five a
  simp only [hav, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, IsEmpty.forall_iff,
    implies_true, and_true] at h
  simp only [hav, lv, p]; omega

theorem add_rel {x y s : Array U64 5#usize} {X Y : Nat} (hx : lv x.val % p = X) (hy : lv y.val % p = Y)
    (h : lv s.val = lv x.val + lv y.val) : lv s.val % p = (X + Y) % p := by
  rw [h, Nat.add_mod, hx, hy]

theorem sub_rel {x y s : Array U64 5#usize} {X Y : Nat} (hx : lv x.val % p = X) (hy : lv y.val % p = Y)
    (hb : lv y.val ≤ 2 * p) (h : lv s.val = lv x.val + 2 * p - lv y.val) :
    lv s.val % p = (X + p - Y) % p := by
  subst hx hy; rw [h]; unfold p at *; omega

theorem mul_rel {x y m : Array U64 5#usize} {X Y : Nat} (hx : lv x.val % p = X) (hy : lv y.val % p = Y)
    (h : lv m.val % p = (lv x.val * lv y.val) % p) : lv m.val % p = X * Y % p := by
  rw [h, Nat.mul_mod, hx, hy]

/-- The four new values of one ladder step, from the (already swapped) inputs, as in section 5. -/
def stepVals (x1 x2 z2 x3 z3 : Nat) : Nat × Nat × Nat × Nat :=
  let A := (x2 + z2) % p
  let AA := A * A % p
  let B := (x2 + p - z2) % p
  let BB := B * B % p
  let E := (AA + p - BB) % p
  let C := (x3 + z3) % p
  let D := (x3 + p - z3) % p
  let DA := D * A % p
  let CB := C * B % p
  (AA * BB % p, E * ((AA + a24 * E) % p) % p, (DA + CB) * (DA + CB) % p,
    x1 * ((DA + p - CB) * (DA + p - CB) % p) % p)

theorem bnd53 {a : Array U64 5#usize} (h : Bnd a) : ∀ x ∈ a.val, x.val < 2^53 :=
  fun x hx => by have := h x hx; omega
theorem bnd54 {a : Array U64 5#usize} (h : Bnd a) : ∀ x ∈ a.val, x.val < 2^54 :=
  fun x hx => by have := h x hx; omega
theorem bndsub {a : Array U64 5#usize} (h : Bnd a) : ∀ x ∈ a.val, x.val ≤ 4503599627370458 :=
  fun x hx => by have := h x hx; omega
theorem w53 {a : Array U64 5#usize} (h : ∀ x ∈ a.val, x.val < 2^54) (x : U64) (hx : x ∈ a.val) :
    x.val < 2^54 := h x hx

@[step] theorem ladder_step.spec (x1 x2 z2 x3 z3 : Array U64 5#usize) (h1 : Bnd x1) (h2 : Bnd x2)
    (h3 : Bnd z2) (h4 : Bnd x3) (h5 : Bnd z3) :
    ladder_step x1 x2 z2 x3 z3 ⦃ r =>
      (lv r.1.val % p, lv r.2.1.val % p, lv r.2.2.1.val % p, lv r.2.2.2.val % p) =
        stepVals (lv x1.val % p) (lv x2.val % p) (lv z2.val % p) (lv x3.val % p) (lv z3.val % p) ∧
      Bnd r.1 ∧ Bnd r.2.1 ∧ Bnd r.2.2.1 ∧ Bnd r.2.2.2 ⦄ := by
  unfold ladder_step
  step with fe_add.spec x2 z2 (bnd53 h2) (bnd53 h3) as ⟨ a, ha, hab ⟩
  step with fe_mul.spec a a hab hab as ⟨ aa, haa, haab ⟩
  step with fe_sub.spec x2 z2 (bnd53 h2) (bndsub h3) as ⟨ b, hb, hbb ⟩
  step with fe_mul.spec b b hbb hbb as ⟨ bb, hbb', hbbb ⟩
  step with fe_sub.spec aa bb (bnd53 haab) (bndsub hbbb) as ⟨ e, he, heb ⟩
  step with fe_add.spec x3 z3 (bnd53 h4) (bnd53 h5) as ⟨ c, hc, hcb ⟩
  step with fe_sub.spec x3 z3 (bnd53 h4) (bndsub h5) as ⟨ d, hd, hdb ⟩
  step with fe_mul.spec d a hdb hab as ⟨ da, hda, hdab ⟩
  step with fe_mul.spec c b hcb hbb as ⟨ cb, hcb', hcbb ⟩
  step with fe_add.spec da cb (bnd53 hdab) (bnd53 hcbb) as ⟨ s, hs, hsb ⟩
  step with fe_mul.spec s s hsb hsb as ⟨ x31, hx31, hx31b ⟩
  step with fe_sub.spec da cb (bnd53 hdab) (bndsub hcbb) as ⟨ t, ht, htb ⟩
  step with fe_mul.spec t t htb htb as ⟨ a1, ha1, ha1b ⟩
  step with fe_mul.spec x1 a1 (bnd54 h1) (bnd54 ha1b) as ⟨ z31, hz31, hz31b ⟩
  step with fe_mul.spec aa bb (bnd54 haab) (bnd54 hbbb) as ⟨ x21, hx21, hx21b ⟩
  step with fe_mul.spec (Array.make 5#usize [121665#u64, 0#u64, 0#u64, 0#u64, 0#u64]) e
    (by simp) heb as ⟨ a2, ha2, ha2b ⟩
  step with fe_add.spec aa a2 (bnd53 haab) (bnd53 ha2b) as ⟨ a3, ha3, ha3b ⟩
  step with fe_mul.spec e a3 heb ha3b as ⟨ z21, hz21, hz21b ⟩
  refine ⟨?_, hx21b, hz21b, hx31b, hz31b⟩
  -- Each intermediate value modulo p is the spec's.
  have rA := add_rel rfl rfl ha
  have rAA := mul_rel rA rA haa
  have rB := sub_rel rfl rfl (lv_le_2p _ (bndsub h3)) hb
  have rBB := mul_rel rB rB hbb'
  have rE := sub_rel rAA rBB (lv_le_2p _ (bndsub hbbb)) he
  have rC := add_rel rfl rfl hc
  have rD := sub_rel rfl rfl (lv_le_2p _ (bndsub h5)) hd
  have rDA := mul_rel rD rA hda
  have rCB := mul_rel rC rB hcb'
  have rS := add_rel rDA rCB hs
  have rX3 := mul_rel rS rS hx31
  have rT := sub_rel rDA rCB (lv_le_2p _ (bndsub hcbb)) ht
  have rT2 := mul_rel rT rT ha1
  have rZ3 := mul_rel rfl rT2 hz31
  have rX2 := mul_rel rAA rBB hx21
  have r24 : lv (Array.make 5#usize [121665#u64, 0#u64, 0#u64, 0#u64, 0#u64]).val % p = a24 := by
    simp [lv, a24, p]
  have rA2 := mul_rel r24 rE ha2
  have rA3 := add_rel rAA rA2 ha3
  have rZ2 := mul_rel rE rA3 hz21
  rw [rX2, rZ2, rX3, rZ3]
  simp only [stepVals, Prod.mk.injEq]
  refine ⟨trivial, ?_, (Nat.mul_mod _ _ _).symm, ?_⟩
  · simp only [Nat.add_mod_mod]
  · rw [← Nat.mul_mod (_ + p - _)]

/-! ## Decoding the inputs -/

theorem decodeUCoordinate_eq (l : List Spec.Byte) (hl : l.length = 32) :
    decodeUCoordinate l = leBytesToNum l % 2 ^ 255 := by
  unfold decodeUCoordinate
  have hA := poly1305.leBytesToNum_lt (l.take 31)
  have ht : (l.take 31).length = 31 := by simp [hl]
  rw [ht] at hA
  have hd : l.drop 31 = [l[31]!] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_of_length_le (by omega),
      getElem!_pos l 31 (by omega)]
  conv => rhs; rw [← List.take_append_drop 31 l, hd]
  rw [leBytesToNum_append_list, leBytesToNum_append_list, ht]
  simp only [leBytesToNum, BitVec.toNat_and]
  have hb := (l[31]!).isLt
  rw [show (127 : BitVec 8).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Bit t of a little-endian number is bit t mod 8 of byte ⌊t / 8⌋. -/
theorem leBytesToNum_bit (l : List Spec.Byte) (t : Nat) (ht : t / 8 < l.length) :
    leBytesToNum l / 2 ^ t % 2 = (l[t / 8]!).toNat / 2 ^ (t % 8) % 2 := by
  obtain ⟨j, s, hs, rfl⟩ : ∃ j s, s < 8 ∧ t = 8 * j + s := ⟨t / 8, t % 8, Nat.mod_lt _ (by omega), by omega⟩
  rw [show (8 * j + s) / 8 = j by omega, show (8 * j + s) % 8 = s by omega] at *
  have hA := poly1305.leBytesToNum_lt (l.take j)
  have htj : (l.take j).length = j := by simp; omega
  rw [htj] at hA
  have hsplit : leBytesToNum l = leBytesToNum (l.take j) +
      2 ^ (8 * j) * ((l[j]!).toNat + 256 * leBytesToNum (l.drop (j + 1))) := by
    conv => lhs; rw [← List.take_append_drop j l]
    rw [leBytesToNum_append_list, htj, List.drop_eq_getElem_cons ht, getElem!_pos l j ht]
    rfl
  rw [hsplit, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hA, zero_add]
  generalize (l[j]!).toNat = b
  generalize leBytesToNum (l.drop (j + 1)) = C
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-! ## The scalar -/

@[step] theorem clamp.spec (k : Array U8 32#usize) :
    clamp k ⦃ c => bytes c =
      ((bytes k).set 0 ((bytes k)[0]! &&& 248)).set 31 (((bytes k)[31]! &&& 127) ||| 64) ⦄ := by
  unfold clamp
  step*
  subst_vars
  apply list_ext_getElem! (n := 32) (by simp [bytes]) (by simp [bytes])
  intro j hj
  rw [verissl.aead.bytes_getElem! _ j (by simpa using hj)]
  by_cases h31 : j = 31
  · subst h31; simp_lists; simp_all
  · by_cases h0 : j = 0
    · subst h0; simp_lists; simp_all
    · simp_lists

/-! ## The ladder loop -/

/-- The ladder state the Rust values stand for. -/
def toS (x2 z2 x3 z3 : Array U64 5#usize) (sw : U64) : State :=
  ⟨lv x2.val % p, lv z2.val % p, lv x3.val % p, lv z3.val % p, sw.val⟩

theorem x25519_loop.spec (x1 x2 z2 x3 z3 : Array U64 5#usize) (k8 : Array U8 32#usize)
    (swap : U64) (t : Usize) (h1 : Bnd x1) (h2 : Bnd x2) (h3 : Bnd z2) (h4 : Bnd x3)
    (h5 : Bnd z3) (hs : swap.val ≤ 1) (ht : t.val ≤ 255) (Sf : State)
    (hinv : (List.range t.val).reverse.foldl (ladderStep (leBytesToNum (bytes k8)) (lv x1.val % p))
      (toS x2 z2 x3 z3 swap) = Sf) :
    x25519_loop k8 x1 x2 z2 x3 z3 swap t ⦃ r =>
      toS r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 = Sf ∧ Bnd r.1 ∧ Bnd r.2.1 ∧ Bnd r.2.2.1 ∧
        Bnd r.2.2.2.1 ∧ r.2.2.2.2.val ≤ 1 ⦄ := by
  unfold x25519_loop
  split
  · step as ⟨ t1, ht1 ⟩
    have hdec : t1.val < t.val := by scalar_tac
    have hrange : (List.range t.val).reverse = t1.val :: (List.range t1.val).reverse := by
      rw [show t.val = t1.val + 1 by scalar_tac, List.range_succ, List.reverse_append]; rfl
    rw [hrange, List.foldl_cons] at hinv
    step as ⟨ i, hi ⟩
    step as ⟨ i1, hi1 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3, _ ⟩
    simp only [lift, bind_ok]
    -- The scalar bit, from the clamped bytes.
    have e1 : i1.val = (k8.val[t1.val / 8]!).val := by
      rw [hi1, ← hi, getElem!_pos _ _ (by simp; scalar_tac)]
    have hkt : (UScalar.cast UScalarTy.U64 (i3 &&& 1#u8)).val = (leBytesToNum (bytes k8) >>> t1.val) &&& 1 := by
      have h1 : (1#u8 : U8).val = 1 := rfl
      rw [UScalar.cast_val_eq, UScalar.val_and, hi3, e1, hi2, h1, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.and_one_is_mod,
        leBytesToNum_bit _ _ (by simp [bytes]; scalar_tac),
        verissl.aead.bytes_getElem! k8 _ (by scalar_tac)]
      simp only [UScalarTy.numBits, UScalar.bv_toNat]
      omega
    generalize hktv : UScalar.cast UScalarTy.U64 (i3 &&& 1#u8) = kt at hkt ⊢
    have hkt1 : kt.val ≤ 1 := by rw [hkt, Nat.and_one_is_mod]; omega
    have hsw : (swap ^^^ kt).val = 0 ∨ (swap ^^^ kt).val = 1 := by
      rw [UScalar.val_xor]
      rcases (show swap.val = 0 ∨ swap.val = 1 by omega) with h | h <;>
        rcases (show kt.val = 0 ∨ kt.val = 1 by omega) with h' | h' <;> simp [h, h']
    step with fe_cswap.spec (swap ^^^ kt) x2 x3 hsw as ⟨ a, b, hab ⟩
    step with fe_cswap.spec (swap ^^^ kt) z2 z3 hsw as ⟨ c, d, hcd ⟩
    have hsv : swap.val ^^^ kt.val = (swap ^^^ kt).val := (UScalar.val_xor _ _).symm
    by_cases hc : (swap ^^^ kt).val = 1
    all_goals
      simp only [hc, ite_true, ite_false, Prod.mk.injEq] at hab hcd
      obtain ⟨ha, hb⟩ := hab
      obtain ⟨hc', hd'⟩ := hcd
      subst a b c d
    · step with ladder_step.spec x1 x3 z3 x2 z2 h1 h4 h5 h2 h3 as ⟨ nx2, nz2, nx3, nz3, hres, g1, g2, g3, g4 ⟩
      have hstep : ladderStep (leBytesToNum (bytes k8)) (lv x1.val % p) (toS x2 z2 x3 z3 swap) t1.val =
          toS nx2 nz2 nx3 nz3 kt := by
        simp only [stepVals, Prod.mk.injEq] at hres
        obtain ⟨r1, r2, r3, r4⟩ := hres
        simp only [ladderStep, toS, ← hkt, hsv, hc, cswap, ite_true, r1, r2, r3, r4, stepVals]
      rw [hstep] at hinv
      step with x25519_loop.spec x1 nx2 nz2 nx3 nz3 k8 kt t1 h1 g1 g2 g3 g4 hkt1 (by scalar_tac) Sf hinv
        as ⟨ o, ho, hb1, hb2, hb3, hb4, hb5 ⟩
      exact ⟨ho, hb1, hb2, hb3, hb4, hb5⟩
    · step with ladder_step.spec x1 x2 z2 x3 z3 h1 h2 h3 h4 h5 as ⟨ nx2, nz2, nx3, nz3, hres, g1, g2, g3, g4 ⟩
      have hstep : ladderStep (leBytesToNum (bytes k8)) (lv x1.val % p) (toS x2 z2 x3 z3 swap) t1.val =
          toS nx2 nz2 nx3 nz3 kt := by
        simp only [stepVals, Prod.mk.injEq] at hres
        obtain ⟨r1, r2, r3, r4⟩ := hres
        simp only [ladderStep, toS, ← hkt, hsv, hc, cswap, ite_false, r1, r2, r3, r4, stepVals]
      rw [hstep] at hinv
      step with x25519_loop.spec x1 nx2 nz2 nx3 nz3 k8 kt t1 h1 g1 g2 g3 g4 hkt1 (by scalar_tac) Sf hinv
        as ⟨ o, ho, hb1, hb2, hb3, hb4, hb5 ⟩
      exact ⟨ho, hb1, hb2, hb3, hb4, hb5⟩
  · simp only [WP.spec_ok]
    have : t.val = 0 := by scalar_tac
    rw [this] at hinv
    exact ⟨hinv, h2, h3, h4, h5, hs⟩
termination_by t.val
decreasing_by all_goals assumption

/-! ## X25519 -/

theorem encode_mod (n : Nat) : encodeUCoordinate (n % p) = encodeUCoordinate n := by
  simp [encodeUCoordinate, Nat.mod_mod]

theorem one_fe : lv (Array.make 5#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64]).val % p = 1 := by
  simp [lv, p]

theorem zero_fe : lv (Array.repeat 5#usize 0#u64).val % p = 0 := by
  simp [lv, Array.repeat_val, List.replicate]

@[step] theorem x25519.spec (k u : Array U8 32#usize) :
    x25519 k u ⦃ o => bytes o = Spec.X25519.x25519 (bytes k) (bytes u) ⦄ := by
  unfold x25519
  step with clamp.spec as ⟨ k1, hk1 ⟩
  step with fe_decode.spec as ⟨ x1, hx1, hx1b ⟩
  have bx1 : Bnd x1 := fun x hx => by have := hx1b x hx; omega
  have bone : Bnd (Array.make 5#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64]) := by simp [Bnd]
  have bzero : Bnd (Array.repeat 5#usize 0#u64) := by simp [Bnd, Array.repeat_val, List.replicate]
  have hK : decodeScalar25519 (bytes k) = leBytesToNum (bytes k1) := by rw [hk1]; rfl
  have hX1 : decodeUCoordinate (bytes u) % p = lv x1.val % p := by
    rw [decodeUCoordinate_eq _ (by simp [bytes]), hx1]
  step with x25519_loop.spec x1 _ _ x1 _ k1 0#u64 255#usize bx1 bone bzero bx1 bone (by simp)
    (by simp) _ rfl as ⟨ x2, z2, x3, z3, sw, hS, b2, b3, b4, b5, bs ⟩
  have hsw : sw.val = 0 ∨ sw.val = 1 := by omega
  step with fe_cswap.spec sw x2 x3 hsw as ⟨ x21, x31, hx ⟩
  step with fe_cswap.spec sw z2 z3 hsw as ⟨ z21, z31, hz ⟩
  have bz : Bnd z21 := by split at hz <;> simp only [Prod.mk.injEq] at hz <;> rw [hz.1] <;> assumption
  have bx : Bnd x21 := by split at hx <;> simp only [Prod.mk.injEq] at hx <;> rw [hx.1] <;> assumption
  step with fe_invert.spec z21 (bnd54 bz) as ⟨ inv, hinv, hinvb ⟩
  step with fe_mul.spec x21 inv (bnd54 bx) (bnd54 hinvb) as ⟨ m, hm, hmb ⟩
  step with fe_encode.spec m (bnd54 hmb) as ⟨ o, ho ⟩
  have hinit : (⟨1, 0, lv x1.val % p, 1, 0⟩ : State) =
      toS (Array.make 5#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64]) (Array.repeat 5#usize 0#u64) x1
        (Array.make 5#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64]) 0#u64 := by
    simp only [toS, one_fe, zero_fe]; rfl
  rw [ho, Spec.X25519.x25519, ← encode_mod, hm, Nat.mul_mod, hinv, hK, hX1]
  simp only []
  rw [hinit, ← hS]
  simp only [toS, cswap]
  split at hx <;> split at hz <;> simp only [Prod.mk.injEq] at hx hz <;> rw [hx.1, hz.1] <;>
    simp_all

end verissl.x25519
