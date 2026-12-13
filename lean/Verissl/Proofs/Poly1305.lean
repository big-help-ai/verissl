import Verissl.Proofs.Poly1305Arith
import Verissl.Proofs.Sha256
import Verissl.Proofs.Bytes
open Aeneas Aeneas.Std Result

/-!
# Poly1305

Proofs that the Aeneas translation of `poly1305` in `src/poly1305.rs` computes `Spec.Poly1305.mac`:
loading little-endian numbers, splitting them into limbs, the loop over 16-byte blocks, and the
output. The limb arithmetic is in `Poly1305Arith`.
-/

namespace verissl.poly1305
open Spec Spec.Poly1305
open verissl.sha256 (bytes msgBytes list_ext_getElem!)
open verissl.bytes (take_succ)

/-! ## Little-endian numbers -/

theorem leBytesToNum_append (l : List Spec.Byte) (b : Spec.Byte) :
    leBytesToNum (l ++ [b]) = leBytesToNum l + b.toNat * 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [leBytesToNum]
  | cons c l ih =>
    simp only [List.cons_append, leBytesToNum, ih, List.length_cons]
    rw [show 8 * (l.length + 1) = 8 * l.length + 8 by ring, pow_add]
    ring

theorem leBytesToNum_lt (l : List Spec.Byte) : leBytesToNum l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [leBytesToNum]
  | cons c l ih =>
    simp only [leBytesToNum, List.length_cons]
    rw [show 8 * (l.length + 1) = 8 * l.length + 8 by ring, pow_add]
    have := c.isLt
    omega

theorem mask26 (x : Nat) : x &&& 67108863 = x % 2 ^ 26 := Nat.and_two_pow_sub_one_eq_mod x 26

@[step] theorem limbs.spec (x : U128) :
    limbs x ⦃ o => lv o.val = x.val ∧ ∀ y ∈ o.val, y.val < 2^26 ⦄ := by
  have hx : x.val < 2 ^ 128 := by scalar_tac
  unfold limbs
  step*
  subst i1 i4 i7 i10 i12
  have hc : (67108863#u128 : U128).val = 67108863 := by simp
  simp only [UScalar.val_and, UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow, lv,
      Array.make_val, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, IsEmpty.forall_iff,
      implies_true, and_true, UScalarTy.numBits, hc] at *
  simp only [mask26] at i_post i3_post i6_post i9_post
  omega

/-- The next byte times 2^(8i) fits in 128 bits next to a number below 2^(8i). -/
theorem load_step (x b i : Nat) (hx : x < 2 ^ (8 * i)) (hb : b < 256) (hi : i < 16) :
    b * 2 ^ (8 * i) < 2 ^ 128 ∧ x + b * 2 ^ (8 * i) < 2 ^ (8 * (i + 1)) := by
  have h1 : b * 2 ^ (8 * i) ≤ 255 * 2 ^ (8 * i) := Nat.mul_le_mul_right _ (by omega)
  have h2 : 2 ^ (8 * (i + 1)) = 256 * 2 ^ (8 * i) := by rw [show 8 * (i + 1) = 8 + 8 * i by ring, pow_add]; rfl
  have h3 : 2 ^ (8 * (i + 1)) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem load_le_loop.spec (b : Slice U8) (off len : Usize) (x : U128) (i : Usize)
    (hb : off.val + len.val ≤ b.length) (hlen : len.val ≤ 16) (hi : i.val ≤ len.val)
    (hx : x.val = leBytesToNum (((msgBytes b).drop off.val).take i.val)) :
    load_le_loop b off len x i ⦃ r => r.val = leBytesToNum (((msgBytes b).drop off.val).take len.val) ⦄ := by
  unfold load_le_loop
  split
  · have hlt := leBytesToNum_lt (((msgBytes b).drop off.val).take i.val)
    have hlen' : (((msgBytes b).drop off.val).take i.val).length = i.val := by
      simp [msgBytes, Slice.length] at *; omega
    rw [hlen', ← hx] at hlt
    step as ⟨ i1, hi1 ⟩
    step as ⟨ i2, hi2 ⟩
    step as ⟨ i3, hi3 ⟩
    step as ⟨ i4, hi4 ⟩
    have hbyte : i3.val < 256 := by simp [hi3]; scalar_tac
    obtain ⟨hs, hsum⟩ := load_step x.val i3.val i.val hlt hbyte (by scalar_tac)
    step as ⟨ i5, hi5, _ ⟩
    have hi5' : i5.val = i3.val * 2 ^ (8 * i.val) := by
      rw [hi5, Nat.shiftLeft_eq, hi4, U128.size, U128.numBits]; simp [UScalarTy.numBits]
      exact hs
    step as ⟨ x1, hx1 ⟩
    · simp only [U128.max, U128.numBits, UScalarTy.numBits]
      have : 2 ^ (8 * (i.val + 1)) ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by scalar_tac)
      omega
    step as ⟨ i6, hi6 ⟩
    have hx1' : x1.val = leBytesToNum (((msgBytes b).drop off.val).take i6.val) := by
      rw [hx1, hi5', hx, hi6, take_succ _ _ (by simp [msgBytes] at *; scalar_tac),
        leBytesToNum_append, hlen']
      congr 2
      simp [hi3, hi2, hi1, msgBytes, List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by scalar_tac)]
      rfl
    step with load_le_loop.spec b off len x1 i6 hb hlen (by scalar_tac) hx1' as ⟨ r, hr ⟩
    exact hr
  · simp only [WP.spec_ok]
    rw [hx, show i.val = len.val by scalar_tac]
termination_by len.val - i.val
decreasing_by scalar_decr_tac

@[step] theorem load_le.spec (b : Slice U8) (off len : Usize)
    (hb : off.val + len.val ≤ b.length) (hlen : len.val ≤ 16) :
    load_le b off len ⦃ r => r.val = leBytesToNum (((msgBytes b).drop off.val).take len.val) ⦄ := by
  unfold load_le
  step with load_le_loop.spec b off len 0#u128 0#usize hb hlen (by simp) (by simp [leBytesToNum])
    as ⟨ r, hr ⟩
  exact hr

/-! ## Message blocks -/

@[step] theorem add.spec (h m : Array U64 5#usize) (hh : ∀ x ∈ h.val, x.val < 2^27)
    (hm : ∀ x ∈ m.val, x.val < 2^26) :
    add h m ⦃ o => lv o.val = lv h.val + lv m.val ∧ ∀ x ∈ o.val, x.val < 2^28 ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, hav⟩ := five h
  obtain ⟨b0, b1, b2, b3, b4, hbv⟩ := five m
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 h a0 a1 a2 a3 a4 hav
  obtain ⟨f0, f1, f2, f3, f4⟩ := index5 m b0 b1 b2 b3 b4 hbv
  simp only [hav, hbv] at hh hm ⊢
  unfold add
  simp only [e0, e1, e2, e3, e4, f0, f1, f2, f3, f4]
  step*
  all_goals limb_omega

theorem leBytesToNum_pad (l : List Spec.Byte) :
    leBytesToNum (l ++ [0x01]) = leBytesToNum l + 2 ^ (8 * l.length) := by
  rw [leBytesToNum_append]; simp

@[step] theorem block_limbs.spec (msg : Slice U8) (off len : Usize)
    (hb : off.val + len.val ≤ msg.length) (h1 : 1 ≤ len.val) (h16 : len.val ≤ 16) :
    block_limbs msg off len ⦃ o =>
      lv o.val = leBytesToNum (((msgBytes msg).drop off.val).take len.val ++ [0x01]) ∧
      ∀ x ∈ o.val, x.val < 2^26 ⦄ := by
  have hlen : (((msgBytes msg).drop off.val).take len.val).length = len.val := by
    simp [msgBytes] at *; omega
  have hlt := leBytesToNum_lt (((msgBytes msg).drop off.val).take len.val)
  rw [hlen] at hlt
  rw [leBytesToNum_pad, hlen]
  unfold block_limbs
  step with load_le.spec as ⟨ n, hn ⟩
  rw [← hn] at hlt ⊢
  split
  · rename_i h
    have h16' : len.val = 16 := by simpa using congrArg UScalar.val h
    step with limbs.spec as ⟨ m, hm, hmb ⟩
    obtain ⟨b0, b1, b2, b3, b4, hbv⟩ := five m
    obtain ⟨f0, f1, f2, f3, f4⟩ := index5 m b0 b1 b2 b3 b4 hbv
    simp only [f0, f1, f2, f3, f4]
    simp only [hbv] at hm hmb
    rw [h16'] at hlt ⊢
    step*
    all_goals limb_omega
  · rename_i h
    have h16' : len.val < 16 := by
      have : len.val ≠ 16 := fun e => h (UScalar.eq_of_val_eq (by simpa using e))
      omega
    step as ⟨ i, hi ⟩
    step as ⟨ i1, hi1, _ ⟩
    have hp : 2 ^ (8 * len.val) < 2 ^ 128 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hi1' : i1.val = 2 ^ (8 * len.val) := by
      rw [hi1, Nat.shiftLeft_eq, hi, U128.size, U128.numBits]; simp [UScalarTy.numBits]
      omega
    have hp2 : 2 ^ (8 * len.val) * 2 ≤ 2 ^ 128 := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    step as ⟨ i2, hi2 ⟩
    step with limbs.spec as ⟨ o, ho, hob ⟩
    exact ⟨by rw [ho, hi2, hi1'], hob⟩

/-! ## The output -/

theorem tag_loop.spec (t : U128) (out : Array U8 16#usize) (i : Usize) (hi : i.val ≤ 16)
    (hinv : ∀ k < i.val, (out.val[k]!).val = t.val / 2 ^ (8 * k) % 256) :
    tag_loop t out i ⦃ r => ∀ k < 16, (r.val[k]!).val = t.val / 2 ^ (8 * k) % 256 ⦄ := by
  unfold tag_loop
  split
  · step*
    intro k hk
    by_cases hki : k = i.val
    · subst hki
      simp_lists [*]
      simp [UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow, *]
    · have := hinv k (by omega)
      simp_lists [*] at this ⊢
      exact this
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 16 - i.val
decreasing_by scalar_decr_tac

/-- Byte `k` of a number only depends on the number modulo 2ʷ when the byte lies below bit `w`. -/
theorem byte_of_mod_pow (N w k : Nat) (hk : 8 * k + 8 ≤ w) :
    N % 2 ^ w / 2 ^ (8 * k) % 256 = N / 2 ^ (8 * k) % 256 := by
  have h : 2 ^ w = 2 ^ (8 * k) * 2 ^ (w - 8 * k) := by rw [← pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact ⟨2 ^ (w - 8 * k - 8), by rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_add]; congr 1; omega⟩

theorem byte_of_mod (N k : Nat) (hk : k < 16) :
    N % 2 ^ 128 / 2 ^ (8 * k) % 256 = N / 2 ^ (8 * k) % 256 :=
  byte_of_mod_pow N 128 k (by omega)

theorem u128_size : U128.size = 2 ^ 128 := by rw [U128.size, U128.numBits]; simp [UScalarTy.numBits]

theorem u64_to_u128 (a : U64) : (UScalar.cast UScalarTy.U128 a).val = a.val := by
  rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; scalar_tac

theorem u128_wadd (x y : U128) : (core.num.U128.wrapping_add x y).val = (x.val + y.val) % 2 ^ 128 := by
  rw [core.num.U128.wrapping_add_val_eq]; simp [u128_size]

@[step] theorem tag.spec (h : Array U64 5#usize) (s : U128) :
    tag h s ⦃ o => bytes o = numTo16LeBytes (lv h.val + s.val) ⦄ := by
  obtain ⟨a0, a1, a2, a3, a4, hav⟩ := five h
  obtain ⟨e0, e1, e2, e3, e4⟩ := index5 h a0 a1 a2 a3 a4 hav
  simp only [hav]
  unfold tag
  simp only [e0, e1, e2, e3, e4]
  step*
  have ht : t.val = (lv [a0, a1, a2, a3, a4] + s.val) % 2 ^ 128 := by
    rw [t_post, u128_wadd, acc_post, u128_wadd, i13_post, u128_wadd, i9_post, u128_wadd, i5_post,
      u128_wadd, i1_post, u64_to_u128, i4_post, i3_post, u64_to_u128, i8_post, i7_post, u64_to_u128,
      i12_post, i11_post, u64_to_u128, i16_post, i15_post, u64_to_u128]
    simp only [Nat.shiftLeft_eq, u128_size, lv]
    omega
  step with tag_loop.spec t _ 0#usize (by simp) (by simp) as ⟨ r, hr ⟩
  apply list_ext_getElem! (n := 16) (by simp [bytes]) (by simp [numTo16LeBytes])
  intro k hk
  have hrk := hr k hk
  rw [ht, byte_of_mod _ _ hk] at hrk
  simp only [bytes, numTo16LeBytes, List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk, List.getElem?_eq_getElem (show k < r.val.length by simp; omega),
    Option.map_some, Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show k < r.val.length by simp; omega),
    Option.getD_some] at hrk
  simp only [UScalar.bv_toNat, hrk, BitVec.toNat_ofNat, pow_mul]
  rfl

/-! ## The block loop -/

/-- The spec's accumulator after `k` blocks. -/
def accum (R : Nat) (M : List Spec.Byte) (k : Nat) : Nat :=
  (List.range k).foldl (init := 0) fun a i =>
    (R * (a + leBytesToNum ((M.drop (16 * i)).take 16 ++ [0x01]))) % p

theorem accum_succ (R : Nat) (M : List Spec.Byte) (k : Nat) :
    accum R M (k + 1) = (R * (accum R M k + leBytesToNum ((M.drop (16 * k)).take 16 ++ [0x01]))) % p := by
  simp [accum, List.range_succ, List.foldl_append]

theorem step_mod (a n R : Nat) : ((a + n) * R) % p = (R * (a % p + n)) % p := by
  rw [mul_comm]
  exact (Nat.ModEq.mul_left R (Nat.ModEq.add_right n (Nat.mod_modEq a p))).symm

theorem take_block (L : List Spec.Byte) (off l : Nat) (hl : l = min 16 (L.length - off)) :
    (L.drop off).take l = (L.drop off).take 16 := by
  by_cases h : 16 ≤ L.length - off
  · rw [hl, Nat.min_eq_left h]
  · rw [hl, Nat.min_eq_right (by omega), List.take_of_length_le (by simp),
      List.take_of_length_le (by simp; omega)]

theorem poly1305_loop.spec (msg : Slice U8) (r h : Array U64 5#usize) (off : Usize)
    (hr : ∀ x ∈ r.val, x.val < 2^26) (hh : ∀ x ∈ h.val, x.val < 2^27)
    (hoff : off.val ≤ msg.length) (halign : off.val % 16 = 0 ∨ off.val = msg.length)
    (hacc : lv h.val % p = accum (lv r.val) (msgBytes msg) ((off.val + 15) / 16)) :
    poly1305_loop msg r h off ⦃ o => (∀ x ∈ o.val, x.val < 2^27) ∧
      lv o.val % p = accum (lv r.val) (msgBytes msg) ((msg.length + 15) / 16) ⦄ := by
  unfold poly1305_loop
  dsimp only
  split
  · have hlt : off.val < msg.length := by scalar_tac
    have hal : off.val % 16 = 0 := by omega
    step as ⟨ i2, hi2 ⟩
    have hlen : (if i2 < 16#usize then Slice.len msg - off else ok 16#usize) ⦃ l =>
        l.val = min 16 (msg.length - off.val) ⦄ := by
      split
      · step*
      · simp only [WP.spec_ok]; scalar_tac
    step with hlen as ⟨ l, hl ⟩
    step with block_limbs.spec msg off l (by omega) (by omega) (by omega) as ⟨ m, hm, hmb ⟩
    step with add.spec h m hh hmb as ⟨ a1, ha1, ha1b ⟩
    step with mul.spec a1 r ha1b hr as ⟨ h1, hh1, hh1b ⟩
    step as ⟨ off1, hoff1 ⟩
    have hk : (off1.val + 15) / 16 = (off.val + 15) / 16 + 1 := by omega
    have hk' : 16 * ((off.val + 15) / 16) = off.val := by omega
    have hmsg : (msgBytes msg).length = msg.length := by simp [msgBytes]
    have hl' : l.val = min 16 ((msgBytes msg).length - off.val) := by rw [hmsg]; exact hl
    have hacc1 : lv h1.val % p = accum (lv r.val) (msgBytes msg) ((off1.val + 15) / 16) := by
      rw [hk, accum_succ, hk', ← take_block _ _ _ hl', ← hm, ← hacc, ← step_mod, ← ha1]
      exact hh1
    step with poly1305_loop.spec msg r h1 off1 hr hh1b (by omega) (by omega) hacc1 as ⟨ o, ho, ho' ⟩
    exact ⟨ho, ho'⟩
  · simp only [WP.spec_ok]
    have : off.val = msg.length := by scalar_tac
    exact ⟨hh, by rw [hacc, this]⟩
termination_by msg.length - off.val
decreasing_by scalar_decr_tac

/-! ## Poly1305 -/

@[step] theorem poly1305.spec (key : Array U8 32#usize) (msg : Slice U8) :
    poly1305 key msg ⦃ o => bytes o = Poly1305.mac (msgBytes msg) (bytes key) ⦄ := by
  have hks : msgBytes (Array.to_slice key) = bytes key := by simp [msgBytes, bytes, Array.to_slice]
  unfold poly1305
  simp only [lift]
  step with load_le.spec as ⟨ i, hi ⟩
  step with limbs.spec as ⟨ r, hr, hrb ⟩
  step with load_le.spec as ⟨ s2, hs2 ⟩
  step with poly1305_loop.spec msg r (Array.repeat 5#usize 0#u64) 0#usize hrb (by simp)
    (by simp) (by simp) (by simp [lv, accum]) as ⟨ h1, hh1b, hh1 ⟩
  step with finalize.spec as ⟨ a, ha ⟩
  step with tag.spec as ⟨ o, ho ⟩
  rw [ho, ha, hh1, hr, hs2, UScalar.val_and, hi, hks, List.drop_zero]
  have hlen : (msgBytes msg).length = msg.length := by simp [msgBytes]
  simp only [mac, accum, clamp, hlen]
  rfl

end verissl.poly1305
