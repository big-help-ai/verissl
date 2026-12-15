import Verissl.Proofs.Sha256Core
open Aeneas Aeneas.Std Result

/-!
# SHA-256: whole messages

Builds on `Sha256Core`: the digest output, the block loader, the loop over full blocks, and the
padding of the last one or two blocks (FIPS 180-4 §5.1.1), giving `finish.spec` for any initial
value, then `sha256_spec` and `sha224_spec`, which relate the Rust `sha256` and `sha224` to
`Spec.Sha256.hash` and `Spec.Sha224.hash`.
-/

namespace verissl.sha256
open Spec Spec.Sha256

theorem getElem!_append' {α} [Inhabited α] (A B : List α) (j : Nat) :
    (A ++ B)[j]! = if j < A.length then A[j]! else B[j - A.length]! := by
  split
  · simp [List.getElem?_append_left (by assumption)]
  · rename_i h
    simp [List.getElem?_append_right (Nat.le_of_not_lt h)]

@[simp] theorem wordToBE_length (w : Word) : (wordToBE w).length = 4 := rfl

/-- Byte `4i + b` of words serialized four bytes each (big- or little-endian). -/
theorem flatMap4_getElem! (f : Word → List Spec.Byte) (hf : ∀ w, (f w).length = 4)
    (ws : List Word) (i b : Nat) (hi : i < ws.length) (hb : b < 4) :
    (ws.flatMap f)[4 * i + b]! = (f ws[i]!)[b]! := by
  induction ws generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
    simp only [List.flatMap_cons, getElem!_append', hf]
    cases i with
    | zero => simp [hb]
    | succ i =>
      simp only [show ¬ 4 * (i + 1) + b < 4 by omega, ite_false,
        show 4 * (i + 1) + b - 4 = 4 * i + b by omega, ih i (by simp at hi; omega)]
      simp

theorem flatMap_wordToBE_getElem! (ws : List Word) (i b : Nat) (hi : i < ws.length) (hb : b < 4) :
    (ws.flatMap wordToBE)[4 * i + b]! = (wordToBE ws[i]!)[b]! :=
  flatMap4_getElem! wordToBE wordToBE_length ws i b hi hb

theorem byte_of_shr (x : BitVec 32) :
    (x >>> 24).setWidth 8 = x.extractLsb' 24 8 ∧ (x >>> 16).setWidth 8 = x.extractLsb' 16 8 ∧
    (x >>> 8).setWidth 8 = x.extractLsb' 8 8 ∧ x.setWidth 8 = x.extractLsb' 0 8 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext i hi; simp)

abbrev digestSpec (state : Array U32 8#usize) : List Spec.Byte := (words state).flatMap wordToBE

theorem digest_byte (state : Array U32 8#usize) (i b : Nat) (hi : i < 8) (hb : b < 4) :
    (digestSpec state)[4 * i + b]! = (wordToBE (state.val[i]!).bv)[b]! := by
  rw [digestSpec, flatMap_wordToBE_getElem! _ _ _ (by simp [words]; omega) hb,
    words_getElem! _ _ (by scalar_tac)]

theorem digest_bytes_loop.spec (state : Array U32 8#usize) (out : Array U8 32#usize) (i : Usize)
    (hi : i.val ≤ 8) (hinv : ∀ k < 4 * i.val, (out.val[k]!).bv = (digestSpec state)[k]!) :
    digest_bytes_loop state out i ⦃ r => ∀ k < 32, (r.val[k]!).bv = (digestSpec state)[k]! ⦄ := by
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
termination_by 8 - i.val
decreasing_by scalar_decr_tac


theorem flatMap4_length (f : Word → List Spec.Byte) (hf : ∀ w, (f w).length = 4) (l : List Word) :
    (l.flatMap f).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons w l ih => simp [List.flatMap_cons, ih, hf]; ring

@[simp] theorem flatMap_wordToBE_length (l : List Word) : (l.flatMap wordToBE).length = 4 * l.length :=
  flatMap4_length wordToBE wordToBE_length l

@[step] theorem digest_bytes.spec (state : Array U32 8#usize) :
    digest_bytes state ⦃ r => bytes r = digestSpec state ⦄ := by
  unfold digest_bytes
  step with digest_bytes_loop.spec as ⟨ r, hr ⟩
  apply list_ext_getElem! (n := 32) (by simp [bytes])
    (by simp only [digestSpec, flatMap_wordToBE_length, words, List.length_map]; simp)
  intro k hk
  rw [← hr k hk]
  simp [bytes, List.getElem?_eq_getElem (show k < r.val.length by simp; omega)]

/-- The message as the spec sees it. -/
abbrev msgBytes (msg : Slice U8) : List Spec.Byte := msg.val.map (·.bv)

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


theorem blocks_take_succ (M : List Spec.Byte) (off : Nat) (h0 : off % 64 = 0) (h : off + 64 ≤ M.length) :
    blocks 64 (M.take (off + 64)) = blocks 64 (M.take off) ++ [(M.drop off).take 64] := by
  unfold blocks
  rw [List.length_take, List.length_take, Nat.min_eq_left h, Nat.min_eq_left (by omega),
    show (off + 64) / 64 = off / 64 + 1 by omega, List.range_succ, List.map_append]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    rw [List.drop_take, List.drop_take, List.take_take, List.take_take]
    rw [Nat.min_eq_left (show 64 ≤ off + 64 - 64 * i by omega),
      Nat.min_eq_left (show 64 ≤ off - 64 * i by omega)]
  · simp only [List.map_cons, List.map_nil, show 64 * (off / 64) = off by omega]
    rw [List.drop_take, List.take_take]
    simp

theorem absorb_loop.spec (I : List Word) (msg : Slice U8) (state : Array U32 8#usize) (off : Usize)
    (hoff : off.val ≤ msg.length) (h64 : off.val % 64 = 0)
    (hst : words state = (blocks 64 ((msgBytes msg).take off.val)).foldl Spec.Sha256.compress I) :
    absorb_loop msg state off ⦃ st off' => off'.val = 64 * (msg.length / 64) ∧
      words st = (blocks 64 ((msgBytes msg).take off'.val)).foldl Spec.Sha256.compress I ⦄ := by
  unfold absorb_loop
  simp only [step_simps]
  let* ⟨ i1, i1_post, i1_post1 ⟩ ← Usize.sub_spec
  spec_split
  · let* ⟨ block, block_post ⟩ ← load_block.spec
    let* ⟨ state1, state1_post ⟩ ← compress.spec
    let* ⟨ off1, off1_post ⟩ ← Usize.add_spec
    step with absorb_loop.spec I
    rw [off1_post, blocks_take_succ _ _ h64 (by simp [msgBytes]; scalar_tac), List.foldl_append,
      ← hst, ← block_post, state1_post]
    · rfl
    · exact ⟨st_post, st_post1⟩
  · simp only [step_simps]
    agrind
termination_by msg.length - off.val
decreasing_by scalar_decr_tac


@[step] theorem absorb.spec (iv : Array U32 8#usize) (msg : Slice U8) :
    absorb iv msg ⦃ st off => off.val = 64 * (msg.length / 64) ∧
      words st = (blocks 64 ((msgBytes msg).take off.val)).foldl Spec.Sha256.compress (words iv) ⦄ := by
  unfold absorb
  step with absorb_loop.spec (words iv) as ⟨ st, off, h1, h2 ⟩
  · simp [blocks]
  · exact ⟨h1, h2⟩

theorem finish_loop.spec (msg : Slice U8) (off rem : Usize) (block : Array U8 64#usize) (i : Usize)
    (hrem : rem.val < 64) (hoff : off.val + rem.val ≤ msg.length) (hi : i.val ≤ rem.val)
    (hinv : ∀ k < 64, (block.val[k]!).bv = if k < i.val then (msgBytes msg)[off.val + k]! else 0) :
    finish_loop msg off rem block i ⦃ r =>
      ∀ k < 64, (r.val[k]!).bv = if k < rem.val then (msgBytes msg)[off.val + k]! else 0 ⦄ := by
  unfold finish_loop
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

theorem blocks_append (A B : List Spec.Byte) (hA : A.length % 64 = 0) :
    blocks 64 (A ++ B) = blocks 64 A ++ blocks 64 B := by
  unfold blocks
  rw [List.length_append, show (A.length + B.length) / 64 = A.length / 64 + B.length / 64 by omega,
    List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  · apply List.map_congr_left
    intro j hj
    simp only [Function.comp, List.drop_append, show 64 * (A.length / 64 + j) - A.length = 64 * j by omega,
      List.drop_eq_nil_of_le (show A.length ≤ 64 * (A.length / 64 + j) by omega), List.nil_append]

theorem blocks_64 (T : List Spec.Byte) (h : T.length = 64) : blocks 64 T = [T] := by
  simp [blocks, h]

theorem blocks_128 (T : List Spec.Byte) (h : T.length = 128) :
    blocks 64 T = [T.take 64, T.drop 64] := by
  simp [blocks, h, List.range_succ]

@[simp] theorem u64ToBE_length (x : BitVec 64) : (u64ToBE x).length = 8 := by simp [u64ToBE]

/-- The padded message splits into the message's full blocks and a tail of one or two blocks. -/
theorem pad_split (M : List Spec.Byte) :
    pad M = M.take (64 * (M.length / 64)) ++
      (M.drop (64 * (M.length / 64)) ++ [0x80] ++ List.replicate ((119 - M.length % 64) % 64) 0 ++
        u64ToBE (BitVec.ofNat 64 (8 * M.length))) := by
  simp only [pad, List.append_assoc]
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

theorem bytes_getElem! {n : Usize} (b : Array U8 n) (k : Nat) (hk : k < n.val) :
    (bytes b)[k]! = (b.val[k]!).bv := by
  have : k < b.val.length := by simp [hk]
  simp [bytes, List.getElem?_eq_getElem this]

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

@[simp] theorem msgBytes_length (msg : Slice U8) : (msgBytes msg).length = msg.length := by
  simp [msgBytes, Slice.length]

/-- The padded message's blocks: the message's full blocks, then the padded tail. -/
theorem fold_pad_eq (M : List Spec.Byte) (I : List Word) :
    (blocks 64 (pad M)).foldl Spec.Sha256.compress I =
      (blocks 64 (M.take (64 * (M.length / 64))) ++
        blocks 64 (M.drop (64 * (M.length / 64)) ++ [0x80] ++
          List.replicate ((119 - (M.drop (64 * (M.length / 64))).length) % 64) 0 ++
          u64ToBE (BitVec.ofNat 64 (8 * M.length)))).foldl Spec.Sha256.compress I := by
  rw [pad_split, blocks_append _ _ (by simp; omega)]
  congr 4
  simp; omega

/-- The Rust `finish` computes the final hash state of the padded message from any initial value. -/
@[step] theorem finish.spec (iv : Array U32 8#usize) (msg : Slice U8) (hlen : 8 * msg.length < 2 ^ 64) :
    finish iv msg ⦃ r => words r = (blocks 64 (pad (msgBytes msg))).foldl Spec.Sha256.compress (words iv) ⦄ := by
  unfold finish
  step with absorb.spec as ⟨ st, off, hoff, hst ⟩
  let* ⟨ rem, rem_post, rem_post1 ⟩ ← Usize.sub_spec
  step with finish_loop.spec as ⟨ block1, hb1 ⟩
  · intro k hk; simp only [zeros_get]; simp
  step with Array.index_mut_usize_spec as ⟨ x, back, hx, hback ⟩
  split
  all_goals
    step*
    have hn : msg.len.val = msg.length := by simp [Slice.length]
    have hbl : bit_len.bv = BitVec.ofNat 64 (8 * msg.length) := by
      apply BitVec.eq_of_toNat_eq
      rw [U64.bv_toNat, bit_len_post, i2_post, UScalar.cast_val_eq, hn]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show msg.length < 2 ^ UScalarTy.U64.numBits by
        have := hlen; simp only [Slice.length] at this ⊢; simp; omega),
        Nat.mod_eq_of_lt (by omega)]
      ring
    have hL : [i4.bv, i6.bv, i8.bv, i10.bv, i12.bv, i14.bv, i16.bv, i17.bv] =
        u64ToBE (BitVec.ofNat 64 (8 * msg.length)) := by
      rw [← hbl, ← bit_len_bytes]
      simp only [i4_post, i6_post, i8_post, i10_post, i12_post, i14_post, i16_post, i17_post, cast_u8_bv,
        i3_post1, i5_post1, i7_post1, i9_post1, i11_post1, i13_post1, i15_post1]
    have hR : ((msgBytes msg).drop off.val).length = rem.val := by simp; scalar_tac
    have hb1' : ∀ k < 64, (block1.val[k]!).bv =
        if k < rem.val then ((msgBytes msg).drop off.val)[k]! else 0 := by
      intro k hk; rw [hb1 k hk]; split <;> simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
    rw [r_post, fold_pad_eq, msgBytes_length, ← hoff]
    first
    | (rw [tail_long _ _ (by scalar_tac) (by scalar_tac) (by simp), List.foldl_append, ← hst]
       simp only [List.foldl_cons, List.foldl_nil, block10_post, block9_post, block8_post, block7_post,
         block6_post, block5_post, block4_post, block3_post, len_bytes, bytes_zeros, hL, x_post, hback,
         base_bytes block1 rem _ (by scalar_tac) hR hb1'])
    | (rw [tail_short _ _ (by scalar_tac) (by simp), List.foldl_append, ← hst]
       simp only [List.foldl_cons, List.foldl_nil, block10_post, block9_post, block8_post, block7_post,
         block6_post, block5_post, block4_post, block3_post, len_bytes, hL, hback,
         base_bytes block1 rem _ (by scalar_tac) hR hb1'])

theorem sha256_spec (msg : Slice U8) (hlen : 8 * msg.length < 2 ^ 64) :
    sha256 msg ⦃ r => bytes r = Spec.Sha256.hash (msgBytes msg) ⦄ := by
  unfold sha256
  step*
  rw [r_post, digestSpec, a_post, H0_words]
  rfl

theorem H0_224_words : words H0_224 = Spec.Sha224.H₀ := by
  unfold H0_224; rfl

theorem sha224_loop.spec (full : Array U8 32#usize) (out : Array U8 28#usize) (i : Usize)
    (hi : i.val ≤ 28) (hinv : ∀ k < i.val, out.val[k]! = full.val[k]!) :
    sha224_loop full out i ⦃ r => ∀ k < 28, r.val[k]! = full.val[k]! ⦄ := by
  unfold sha224_loop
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
termination_by 28 - i.val
decreasing_by scalar_decr_tac

theorem sha224_spec (msg : Slice U8) (hlen : 8 * msg.length < 2 ^ 64) :
    sha224 msg ⦃ r => bytes r = Spec.Sha224.hash (msgBytes msg) ⦄ := by
  unfold sha224
  step*
  step with sha224_loop.spec as ⟨ r, hr ⟩
  have hlen' : ((List.foldl Sha256.compress (words H0_224) (blocks 64 (pad (msgBytes msg)))).flatMap
      wordToBE).length = 32 := by rw [← a_post, ← digestSpec, ← full_post]; simp [bytes]
  apply list_ext_getElem! (n := 28) (by simp [bytes])
    (by rw [Spec.Sha224.hash, ← H0_224_words, List.length_take, hlen']; rfl)
  intro k hk
  rw [bytes_getElem! _ _ (by simpa using hk), hr k hk, ← bytes_getElem! _ _ (by simp; omega), full_post,
    digestSpec, a_post, Spec.Sha224.hash, ← H0_224_words]
  simp [List.getElem!_eq_getElem?_getD, hk]

end verissl.sha256
