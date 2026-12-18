import Verissl.Proofs.Sha256Core
open Aeneas Aeneas.Std Result

/-!
# Padding shared by MD5, SHA-1 and SHA-256

RFC 1321 §3.1-3.2 and FIPS 180-4 §5.1.1 pad a message the same way, apart from the byte order of
the 64-bit length at the end: the message, `0x80`, zeros, then the 8 length bytes `L`. The Rust
module `md` loads the full blocks and builds the last one or two; `tail.spec` says those blocks,
after the message's full blocks, are exactly the blocks of `padded M L`, which is
`Spec.Sha256.pad M` when `L` is the big-endian length and `Spec.Md5.pad M` when it is little-endian.
-/

namespace verissl.md
open Spec Spec.Sha256
open verissl.sha256 (bytes msgBytes msgBytes_length list_ext_getElem! getElem!_append' bytes_getElem!)

theorem load_block_loop.spec (msg : Slice U8) (off : Usize) (block : Array U8 64#usize) (i : Usize)
    (hoff : off.val + 64 ≤ msg.length) (hi : i.val ≤ 64)
    (hinv : ∀ k < i.val, (block.val[k]!).bv = (msgBytes msg)[off.val + k]!) :
    load_block_loop msg off block i ⦃ r =>
      ∀ k < 64, (r.val[k]!).bv = (msgBytes msg)[off.val + k]! ⦄ := by
  unfold load_block_loop
  split
  · step*
    intro k hk
    subst a_post
    by_cases hki : k = i.val
    · subst hki
      simp_lists [*]
    · have := hinv k (by scalar_tac)
      simp_lists at this ⊢
      exact this
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 64 - i.val
decreasing_by scalar_decr_tac

@[step] theorem load_block.spec (msg : Slice U8) (off : Usize) (hoff : off.val + 64 ≤ msg.length) :
    load_block msg off ⦃ r => bytes r = ((msgBytes msg).drop off.val).take 64 ⦄ := by
  unfold load_block
  step with load_block_loop.spec as ⟨ r, hr ⟩
  apply list_ext_getElem! (n := 64) (by simp [bytes]) (by simp [msgBytes]; scalar_tac)
  intro k hk
  rw [show (bytes r)[k]! = (r.val[k]!).bv by
        simp [bytes, List.getElem?_eq_getElem (show k < r.val.length by simp; omega)], hr k hk]
  simp [hk, List.getElem?_drop]


/-- The first `off + n` bytes in blocks of `n`: those of the first `off`, then one more block. -/
theorem blocks_take_succ {n : Nat} (M : List Spec.Byte) (off : Nat) (h0 : off % n = 0)
    (h : off + n ≤ M.length) (hn : 0 < n := by omega) :
    blocks n (M.take (off + n)) = blocks n (M.take off) ++ [(M.drop off).take n] := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h0
  unfold blocks
  rw [List.length_take, List.length_take, Nat.min_eq_left h, Nat.min_eq_left (by omega),
    show (n * q + n) / n = q + 1 by rw [← Nat.mul_succ, Nat.mul_div_cancel_left _ hn],
    Nat.mul_div_cancel_left _ hn, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    have : n * (i + 1) ≤ n * q := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at this
    rw [List.drop_take, List.drop_take, List.take_take, List.take_take]
    rw [Nat.min_eq_left (show n ≤ n * q + n - n * i by omega),
      Nat.min_eq_left (show n ≤ n * q - n * i by omega)]
  · simp only [List.map_cons, List.map_nil]
    rw [List.drop_take, List.take_take]
    simp

theorem tail_loop.spec (msg : Slice U8) (off rem : Usize) (block : Array U8 64#usize) (i : Usize)
    (hrem : rem.val < 64) (hoff : off.val + rem.val ≤ msg.length) (hi : i.val ≤ rem.val)
    (hinv : ∀ k < 64, (block.val[k]!).bv = if k < i.val then (msgBytes msg)[off.val + k]! else 0) :
    tail_loop msg off rem block i ⦃ r =>
      ∀ k < 64, (r.val[k]!).bv = if k < rem.val then (msgBytes msg)[off.val + k]! else 0 ⦄ := by
  unfold tail_loop
  split
  · step*
    intro k hk
    subst a_post
    by_cases hki : k = i.val
    · subst hki
      simp_lists [*]
      simp
    · have := hinv k hk
      simp_lists at this ⊢
      rw [this]
      by_cases hlt : k < i.val
      · simp [hlt, show k < i3.val by scalar_tac]
      · simp [hlt, show ¬ k < i3.val by scalar_tac]
  · simp only [WP.spec_ok]
    intro k hk
    rw [hinv k hk, show i.val = rem.val by scalar_tac]
termination_by rem.val - i.val
decreasing_by scalar_decr_tac

/-! ### Padding, on the spec side -/

theorem blocks_append {n : Nat} (A B : List Spec.Byte) (hA : A.length % n = 0) (hn : 0 < n := by omega) :
    blocks n (A ++ B) = blocks n A ++ blocks n B := by
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hA
  unfold blocks
  rw [List.length_append, hq, Nat.mul_add_div hn, Nat.mul_div_cancel_left _ hn, List.range_add,
    List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    have : n * (i + 1) ≤ n * q := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at this
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  · apply List.map_congr_left
    intro j hj
    have : n * (q + j) = n * q + n * j := Nat.mul_add _ _ _
    simp only [Function.comp, List.drop_append, hq, this, Nat.add_sub_cancel_left]
    rw [List.drop_eq_nil_of_le (show A.length ≤ n * q + n * j by omega), List.nil_append]

theorem blocks_64 (T : List Spec.Byte) (h : T.length = 64) : blocks 64 T = [T] := by
  simp [blocks, h]

theorem blocks_128 (T : List Spec.Byte) (h : T.length = 128) :
    blocks 64 T = [T.take 64, T.drop 64] := by
  simp [blocks, h, List.range_succ]

@[simp] theorem u64ToBE_length (x : BitVec 64) : (u64ToBE x).length = 8 := by simp [u64ToBE]

/-- The message, `0x80`, zeros up to 56 mod 64 bytes, then the 8 length bytes `L`. -/
def padded (M L : List Spec.Byte) : List Spec.Byte :=
  M ++ [0x80] ++ List.replicate ((119 - M.length % 64) % 64) 0 ++ L

/-- The padded message splits into the message's full blocks and a tail of one or two blocks. -/
theorem pad_split (M L : List Spec.Byte) :
    padded M L = M.take (64 * (M.length / 64)) ++
      (M.drop (64 * (M.length / 64)) ++ [0x80] ++ List.replicate ((119 - M.length % 64) % 64) 0 ++ L) := by
  simp only [padded, List.append_assoc]
  rw [← List.append_assoc (List.take _ M), List.take_append_drop]

/-- The block that holds the rest of the message, the `0x80` byte and zeros. -/
abbrev base (R : List Spec.Byte) : List Spec.Byte := R ++ [0x80] ++ List.replicate (63 - R.length) 0

theorem base_length (R : List Spec.Byte) (h : R.length < 64) : (base R).length = 64 := by
  simp [base]; omega

theorem base_take56 (R : List Spec.Byte) (h : R.length < 56) :
    (base R).take 56 = R ++ [0x80] ++ List.replicate (55 - R.length) 0 := by
  rw [base, show 63 - R.length = (55 - R.length) + 8 by omega, List.replicate_add,
    ← List.append_assoc, List.take_left' (by simp; omega)]

theorem zeros_get {n : Usize} (k : Nat) : ((Array.repeat n (0#u8)).val[k]!).bv = 0 := by
  rw [Array.repeat_val]
  by_cases hk : k < n.val
  · rw [getElem!_pos _ _ (by simpa using hk)]; simp
  · rw [getElem!_neg _ _ (by simpa using hk)]; rfl

theorem tail_short (R L : List Spec.Byte) (hR : R.length < 56) (hL : L.length = 8) :
    blocks 64 (R ++ [0x80] ++ List.replicate ((119 - R.length) % 64) 0 ++ L) =
      [(base R).take 56 ++ L] := by
  rw [show (119 - R.length) % 64 = 55 - R.length by omega, blocks_64 _ (by simp [hL]; omega),
    base_take56 R hR]

theorem tail_long (R L : List Spec.Byte) (hR1 : 56 ≤ R.length) (hR2 : R.length < 64) (hL : L.length = 8) :
    blocks 64 (R ++ [0x80] ++ List.replicate ((119 - R.length) % 64) 0 ++ L) =
      [base R, (List.replicate 64 (0 : Spec.Byte)).take 56 ++ L] := by
  rw [show (119 - R.length) % 64 = (63 - R.length) + 56 by omega, blocks_128 _ (by simp [hL]; omega),
    List.replicate_add,
    show R ++ [0x80] ++ (List.replicate (63 - R.length) 0 ++ List.replicate 56 0) ++ L =
      base R ++ (List.replicate 56 0 ++ L) by simp [base],
    List.take_left' (base_length R hR2), List.drop_left' (base_length R hR2), List.take_replicate]
  simp

/-! ### Padding, on the code side -/

theorem base_bytes (block : Array U8 64#usize) (rem : Usize) (R : List Spec.Byte)
    (hrem : rem.val < 64) (hR : R.length = rem.val)
    (hb : ∀ k < 64, (block.val[k]!).bv = if k < rem.val then R[k]! else 0) :
    bytes (block.set rem 128#u8) = base R := by
  apply list_ext_getElem! (n := 64) (by simp [bytes]) (by simp [base]; omega)
  intro k hk
  rw [bytes_getElem! _ _ (by simpa using hk)]
  simp only [base, getElem!_append', List.length_append, List.length_cons, List.length_nil, hR]
  by_cases hkr : k = rem.val
  · subst hkr; simp_lists; simp
  · have := hb k hk
    simp_lists at this ⊢
    rw [this]
    by_cases hlt : k < rem.val
    · simp [hlt, show k < rem.val + 1 by omega]
    · simp [hlt, show ¬ k < rem.val + 1 by omega,
        show k - (rem.val + 1) < 63 - rem.val by omega]

theorem len_bytes (b : Array U8 64#usize) (y₀ y₁ y₂ y₃ y₄ y₅ y₆ y₇ : U8) :
    bytes ((((((((b.set 56#usize y₀).set 57#usize y₁).set 58#usize y₂).set 59#usize y₃).set 60#usize y₄).set
      61#usize y₅).set 62#usize y₆).set 63#usize y₇) =
      (bytes b).take 56 ++ [y₀.bv, y₁.bv, y₂.bv, y₃.bv, y₄.bv, y₅.bv, y₆.bv, y₇.bv] := by
  apply list_ext_getElem! (n := 64) (by simp [bytes]) (by simp [bytes])
  intro k hk
  rw [bytes_getElem! _ _ (by simpa using hk), getElem!_append']
  simp only [List.length_take, bytes, List.length_map, Array.property]
  by_cases hk56 : k < 56
  · simp_lists
    simp [hk56]
  · rcases (show k = 56 ∨ k = 57 ∨ k = 58 ∨ k = 59 ∨ k = 60 ∨ k = 61 ∨ k = 62 ∨ k = 63 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_lists <;> simp

theorem bit_len_bytes (x : BitVec 64) :
    [(x >>> 56).setWidth 8, (x >>> 48).setWidth 8, (x >>> 40).setWidth 8, (x >>> 32).setWidth 8,
     (x >>> 24).setWidth 8, (x >>> 16).setWidth 8, (x >>> 8).setWidth 8, x.setWidth 8] = u64ToBE x := by
  simp only [u64ToBE, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> (ext i hi; simp)

theorem bytes_zeros : bytes (Array.repeat 64#usize (0#u8)) = List.replicate 64 0 := by
  simp [bytes, Array.repeat_val]

theorem cast_u8_bv (y : U64) : (UScalar.cast UScalarTy.U8 y).bv = y.bv.setWidth 8 := by
  simp [UScalar.cast_bv_eq]

theorem bytes8 (a : Array U8 8#usize) :
    bytes a = [(a.val[0]!).bv, (a.val[1]!).bv, (a.val[2]!).bv, (a.val[3]!).bv, (a.val[4]!).bv,
      (a.val[5]!).bv, (a.val[6]!).bv, (a.val[7]!).bv] := by
  apply list_ext_getElem! (n := 8) (by simp [bytes]) (by simp)
  intro k hk
  rw [bytes_getElem! _ _ (by simpa using hk)]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

@[step] theorem with_len.spec (b : Array U8 64#usize) (len : Array U8 8#usize) :
    with_len b len ⦃ r => bytes r = (bytes b).take 56 ++ bytes len ⦄ := by
  unfold with_len
  step*
  rw [bytes8 len]
  simp only [r_post, block7_post, block6_post, block5_post, block4_post, block3_post, block2_post,
    block1_post, len_bytes, i_post, i1_post, i2_post, i3_post, i4_post, i5_post, i6_post, i7_post]
  simp_lists

theorem bits_bv (n : Usize) (bits i : U64) (hi : i = UScalar.cast UScalarTy.U64 n)
    (hbits : bits.val = i.val * 8) (h : 8 * n.val < 2 ^ 64) : bits.bv = BitVec.ofNat 64 (8 * n.val) := by
  apply BitVec.eq_of_toNat_eq
  rw [U64.bv_toNat, hbits, hi, UScalar.cast_val_eq]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show n.val < 2 ^ UScalarTy.U64.numBits by simp; omega),
    Nat.mod_eq_of_lt (by omega)]
  ring

theorem le_len_bytes (x : BitVec 64) :
    [x.setWidth 8, (x >>> 8).setWidth 8, (x >>> 16).setWidth 8, (x >>> 24).setWidth 8,
     (x >>> 32).setWidth 8, (x >>> 40).setWidth 8, (x >>> 48).setWidth 8, (x >>> 56).setWidth 8] =
      u64ToLE x := by
  simp only [u64ToLE, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> (ext i hi; simp)

@[step] theorem be_bit_len.spec (n : Usize) (h : 8 * n.val < 2 ^ 64) :
    be_bit_len n ⦃ r => bytes r = u64ToBE (BitVec.ofNat 64 (8 * n.val)) ⦄ := by
  unfold be_bit_len
  step*
  rw [← bits_bv n bits i i_post bits_post h, ← bit_len_bytes]
  simp only [bytes, Array.make_val, List.map_cons, List.map_nil, i2_post, i4_post, i6_post, i8_post,
    i10_post, i12_post, i14_post, i15_post, cast_u8_bv, i1_post1, i3_post1, i5_post1, i7_post1, i9_post1,
    i11_post1, i13_post1]

@[step] theorem le_bit_len.spec (n : Usize) (h : 8 * n.val < 2 ^ 64) :
    le_bit_len n ⦃ r => bytes r = u64ToLE (BitVec.ofNat 64 (8 * n.val)) ⦄ := by
  unfold le_bit_len
  step*
  rw [← bits_bv n bits i i_post bits_post h, ← le_len_bytes]
  simp only [bytes, Array.make_val, List.map_cons, List.map_nil, cast_u8_bv, *]

/-- The padded message's blocks: the message's full blocks, then the padded tail. -/
theorem pad_blocks (M L : List Spec.Byte) :
    blocks 64 (padded M L) =
      blocks 64 (M.take (64 * (M.length / 64))) ++
        blocks 64 (M.drop (64 * (M.length / 64)) ++ [0x80] ++
          List.replicate ((119 - (M.drop (64 * (M.length / 64))).length) % 64) 0 ++ L) := by
  rw [pad_split, blocks_append _ _ (by simp; omega)]
  congr 3
  simp; omega

@[step] theorem tail.spec (msg : Slice U8) (off : Usize) (len : Array U8 8#usize)
    (hoff : off.val = 64 * (msg.length / 64)) :
    tail msg off len ⦃ last extra two =>
      blocks 64 (padded (msgBytes msg) (bytes len)) =
        blocks 64 ((msgBytes msg).take off.val) ++ (if two then [bytes last, bytes extra] else [bytes last]) ⦄ := by
  unfold tail
  let* ⟨ rem, rem_post, rem_post1 ⟩ ← Usize.sub_spec
  step with tail_loop.spec as ⟨ block1, hb1 ⟩
  · intro k hk; simp only [zeros_get]; simp
  step with Array.index_mut_usize_spec as ⟨ x, back, hx, hback ⟩
  step*
  all_goals
    have hR : ((msgBytes msg).drop off.val).length = rem.val := by simp; scalar_tac
    have hb1' : ∀ k < 64, (block1.val[k]!).bv =
        if k < rem.val then ((msgBytes msg).drop off.val)[k]! else 0 := by
      intro k hk; rw [hb1 k hk]; split <;> simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
    rw [pad_blocks, msgBytes_length, ← hoff]
  · rw [tail_long _ _ (by scalar_tac) (by scalar_tac) (by simp [bytes]), ite_true, a1_post, hback,
      base_bytes block1 rem _ (by scalar_tac) hR hb1', bytes_zeros]
  · rw [tail_short _ _ (by scalar_tac) (by simp [bytes])]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [a_post, hback,
      base_bytes block1 rem _ (by scalar_tac) hR hb1']

end verissl.md
