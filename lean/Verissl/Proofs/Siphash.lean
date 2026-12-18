import Verissl.Proofs.Md
import Verissl.Proofs.X25519Codec
import Verissl.Spec.Siphash
open Aeneas Aeneas.Std Result

/-!
# SipHash

Proofs that the Aeneas translation of `src/siphash.rs` computes `Spec.Siphash.mac` and
`Spec.Siphash.mac128` for every key, message and pair of round counts, ending in `siphash_spec`
and `siphash128_spec`. Words are read with Poly1305's proven `load_le`, and the message is split
into 8-byte words with the block lemmas of `Proofs/Md.lean`.
-/

namespace verissl.siphash
open Spec Spec.Siphash
open verissl.sha256 (bytes msgBytes msgBytes_length list_ext_getElem! bytes_getElem! getElem!_append')
open verissl.poly1305 (leBytesToNum_lt)
open verissl.x25519 (leBytesToNum_append_list)

/-- The state as the spec sees it. -/
abbrev st (s : Array U64 4#usize) : List W := s.val.map (·.bv)

theorem rotl_bv (x : U64) (n : U32) : (core.num.U64.rotate_left x n).bv = x.bv.rotateLeft n.val := rfl
@[simp] theorem wadd_bv (x y : U64) : (core.num.U64.wrapping_add x y).bv = x.bv + y.bv := rfl

theorem List.four {α} (l : List α) (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

theorem st_eq (s : Array U64 4#usize) :
    st s = [(s.val[0]!).bv, (s.val[1]!).bv, (s.val[2]!).bv, (s.val[3]!).bv] := by
  obtain ⟨a, b, c, d, hs⟩ := List.four s.val (by simp)
  simp [st, hs]

@[step] theorem sip_round.spec (v : Array U64 4#usize) :
    sip_round v ⦃ r => st r = sipRound (st v) ⦄ := by
  unfold sip_round
  step*
  rw [st_eq v]
  simp only [sipRound, ROTL, List.getElem!_cons_zero, List.getElem!_cons_succ]
  simp only [st, Array.make_val, List.map_cons, List.map_nil, *, wadd_bv, rotl_bv]
  simp_lists
  rfl

theorem repeat_succ' {α} (f : α → α) (n : Nat) (a : α) :
    Nat.repeat f (n + 1) a = Nat.repeat f n (f a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg f (ih a)

theorem rounds_loop.spec (n : Usize) (s : Array U64 4#usize) (i : Usize) (hi : i.val ≤ n.val) :
    rounds_loop n s i ⦃ r => st r = Nat.repeat sipRound (n.val - i.val) (st s) ⦄ := by
  unfold rounds_loop
  split
  · step*
    rw [r_post, s1_post, show n.val - i.val = (n.val - i1.val) + 1 by scalar_tac, repeat_succ']
  · step*
    rw [show n.val - i.val = 0 by scalar_tac]
    rfl
termination_by n.val - i.val
decreasing_by scalar_decr_tac

@[step] theorem rounds.spec (v : Array U64 4#usize) (n : Usize) :
    rounds v n ⦃ r => st r = Nat.repeat sipRound n.val (st v) ⦄ := by
  unfold rounds
  step with rounds_loop.spec as ⟨ r, hr ⟩
  simpa using hr

@[step] theorem absorb_word.spec (v : Array U64 4#usize) (m : U64) (c : Usize) :
    absorb_word v m c ⦃ r => st r = compress c.val (st v) m.bv ⦄ := by
  unfold absorb_word
  step*
  have hs : st s = Nat.repeat sipRound c.val [(st v)[0]!, (st v)[1]!, (st v)[2]!, (st v)[3]! ^^^ m.bv] := by
    rw [s_post, st_eq v]
    simp only [st, Array.make_val, List.map_cons, List.map_nil, i_post, i1_post, i2_post, i4_post1, i3_post,
      List.getElem!_cons_zero, List.getElem!_cons_succ]
    simp_lists
  simp only [compress]
  rw [← hs, st_eq s]
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, st, Array.make_val, List.map_cons, List.map_nil,
    i6_post1, i5_post, i7_post, i8_post, i9_post]
  simp_lists

theorem cast64_bv (x : U128) : (UScalar.cast UScalarTy.U64 x).bv = BitVec.ofNat 64 x.val := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem cast64_usize_bv (x : Usize) : (UScalar.cast UScalarTy.U64 x).bv = BitVec.ofNat 64 x.val := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem key_slice (key : Array U8 16#usize) : msgBytes (Array.to_slice key) = bytes key := by
  simp [msgBytes, bytes, Array.to_slice]

@[step] theorem init.spec (key : Array U8 16#usize) (wide : Bool) :
    init key wide ⦃ r => st r = Spec.Siphash.init (bytes key) wide ⦄ := by
  unfold init
  have hlen : (bytes key).length = 16 := by simp [bytes]
  cases wide
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    step*
    have hk0 : k0.bv = le64 ((bytes key).take 8) := by
      simp only [k0_post, cast64_bv, i_post, s_post, key_slice, List.drop_zero]; rfl
    have hk1 : k1.bv = le64 ((bytes key).drop 8) := by
      simp only [k1_post, cast64_bv, i1_post, s1_post, key_slice,
        List.take_of_length_le (show ((bytes key).drop 8).length ≤ 8 by simp [hlen])]; rfl
    simp only [Spec.Siphash.init, st, Array.make_val, List.map_cons, List.map_nil, ← hk0, ← hk1, *,
      UScalar.bv_xor]
    simp

@[step] theorem finalize.spec (v : Array U64 4#usize) (x : U64) (d : Usize) :
    finalize v x d ⦃ s h => st s = Nat.repeat sipRound d.val [(st v)[0]!, (st v)[1]!, (st v)[2]! ^^^ x.bv, (st v)[3]!] ∧
      h.bv = fold (st s) ⦄ := by
  unfold finalize
  step*
  refine ⟨?_, ?_⟩
  · rw [s_post, st_eq v]
    simp only [st, Array.make_val, List.map_cons, List.map_nil, i_post, i1_post, i3_post1, i2_post, i4_post,
      List.getElem!_cons_zero, List.getElem!_cons_succ]
    simp_lists
  · rw [st_eq s]
    simp only [fold, List.getElem!_cons_zero, List.getElem!_cons_succ, i11_post1, i9_post1, i7_post1,
      i5_post, i6_post, i8_post, i10_post]
    simp_lists

theorem store_le_loop.spec (x : U64) (out : Array U8 8#usize) (i : Usize) (hi : i.val ≤ 8)
    (hinv : ∀ k < i.val, (out.val[k]!).bv = (u64ToLE x.bv)[k]!) :
    store_le_loop x out i ⦃ r => ∀ k < 8, (r.val[k]!).bv = (u64ToLE x.bv)[k]! ⦄ := by
  unfold store_le_loop
  split
  · step*
    intro k hk
    subst a_post
    by_cases hki : k = i.val
    · subst hki
      simp_lists
      simp only [i3_post, md.cast_u8_bv, i2_post1, i1_post]
      simp only [u64ToLE, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
        (show i.val < 8 by scalar_tac), Option.map_some, Option.getD_some]
      ext j hj
      simp
    · have := hinv k (by scalar_tac)
      simp_lists at this ⊢
      exact this
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 8 - i.val
decreasing_by scalar_decr_tac

@[step] theorem store_le.spec (x : U64) : store_le x ⦃ r => bytes r = u64ToLE x.bv ⦄ := by
  unfold store_le
  step with store_le_loop.spec as ⟨ r, hr ⟩
  apply list_ext_getElem! (n := 8) (by simp [bytes]) (by simp [u64ToLE])
  intro k hk
  rw [bytes_getElem! _ _ (by simpa using hk), hr k hk]

/-- The message's 8-byte words so far, folded into the state from `V`. -/
abbrev folded (c : Nat) (V : List W) (M : List Spec.Byte) : List W :=
  ((blocks 8 M).map le64).foldl (compress c) V

theorem absorb_loop.spec (V : List W) (msg : Slice U8) (c : Usize) (s : Array U64 4#usize) (off : Usize)
    (hoff : off.val ≤ msg.length) (h8 : off.val % 8 = 0)
    (hst : st s = folded c.val V ((msgBytes msg).take off.val)) :
    absorb_loop msg c s off ⦃ s' off' => off'.val = 8 * (msg.length / 8) ∧
      st s' = folded c.val V ((msgBytes msg).take off'.val) ⦄ := by
  unfold absorb_loop
  simp only [step_simps]
  let* ⟨ i1, i1_post, i1_post1 ⟩ ← Usize.sub_spec
  spec_split
  · let* ⟨ i2, i2_post ⟩ ← poly1305.load_le.spec
    let* ⟨ i3, i3_post ⟩ ← UScalar.cast.step_spec
    let* ⟨ s1, s1_post ⟩ ← absorb_word.spec
    let* ⟨ off1, off1_post ⟩ ← Usize.add_spec
    step with absorb_loop.spec V
    · unfold folded at hst ⊢
      rw [off1_post, md.blocks_take_succ _ _ h8 (by simp [msgBytes]; scalar_tac), List.map_append,
        List.foldl_append, ← hst, s1_post]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, i3_post, cast64_bv, i2_post]
      rfl
    · exact ⟨s'_post, s'_post1⟩
  · simp only [step_simps]
    agrind
termination_by msg.length - off.val
decreasing_by scalar_decr_tac

theorem leBytesToNum_zeros (k : Nat) : leBytesToNum (List.replicate k (0 : Spec.Byte)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, leBytesToNum, ih]; rfl

/-- The last word: the remaining bytes `R`, zeros, and the length's low byte on top. -/
theorem last_word (R : List Spec.Byte) (len : Nat) (hR : R.length < 8) :
    BitVec.ofNat 64 (leBytesToNum R) ||| (BitVec.ofNat 64 len <<< 56) =
      le64 (R ++ List.replicate (7 - R.length) 0 ++ [BitVec.ofNat 8 len]) := by
  have ha : leBytesToNum R < 2 ^ 56 :=
    lt_of_lt_of_le (leBytesToNum_lt R) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb : (len % 2 ^ 64 * 2 ^ 56) % 2 ^ 64 = len % 256 * 2 ^ 56 := by
    rw [show (2 : Nat) ^ 64 = 256 * 2 ^ 56 by norm_num, Nat.mul_mod_mul_right,
      Nat.mod_mod_of_dvd _ (by norm_num)]
  apply BitVec.eq_of_toNat_eq
  rw [le64, BitVec.toNat_ofNat, leBytesToNum_append_list, leBytesToNum_append_list, leBytesToNum_zeros]
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, hb,
    leBytesToNum, List.length_append, List.length_replicate]
  rw [Nat.mod_eq_of_lt (show leBytesToNum R < 2 ^ 64 by omega), Nat.lor_comm,
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq,
    show 8 * (R.length + (7 - R.length)) = 56 by omega]
  simp only [mul_zero, add_zero]
  have h8 : len % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by norm_num)
  rw [Nat.mod_eq_of_lt (show leBytesToNum R + 2 ^ 56 * (len % 2 ^ 8) < 2 ^ 64 by omega)]
  norm_num
  ring

/-- The padded message in words: the full 8-byte words, then the last word. -/
theorem pad_blocks (M : List Spec.Byte) :
    blocks 8 (Spec.Siphash.pad M) = blocks 8 (M.take (8 * (M.length / 8))) ++
      [M.drop (8 * (M.length / 8)) ++ List.replicate (7 - (M.drop (8 * (M.length / 8))).length) 0 ++
        [BitVec.ofNat 8 M.length]] := by
  have hR : (M.drop (8 * (M.length / 8))).length = M.length % 8 := by simp; omega
  have e : Spec.Siphash.pad M = M.take (8 * (M.length / 8)) ++
      (M.drop (8 * (M.length / 8)) ++ List.replicate (7 - (M.drop (8 * (M.length / 8))).length) 0 ++
        [BitVec.ofNat 8 M.length]) := by
    rw [Spec.Siphash.pad, hR, show (7 - M.length % 8) % 8 = 7 - M.length % 8 by omega]
    simp only [List.append_assoc]
    rw [← List.append_assoc (M.take _), List.take_append_drop]
  rw [e, md.blocks_append _ _ (by simp; omega)]
  congr 1
  have hT : (M.drop (8 * (M.length / 8)) ++ List.replicate (7 - (M.drop (8 * (M.length / 8))).length) 0 ++
      [BitVec.ofNat 8 M.length]).length = 8 := by
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, hR]
    omega
  rw [blocks, hT]
  simp [hT]
  omega

@[step] theorem absorb.spec (v : Array U64 4#usize) (msg : Slice U8) (c : Usize) :
    absorb v msg c ⦃ r => st r = Spec.Siphash.absorb c.val (st v) (msgBytes msg) ⦄ := by
  unfold absorb
  step with absorb_loop.spec (st v) as ⟨ s, off, hoff, hs ⟩
  · simp [folded, blocks]
  step*
  have hR : ((msgBytes msg).drop off.val).length < 8 := by simp [Slice.length] at *; omega
  have hlast : last.bv = le64 ((msgBytes msg).drop off.val ++
      List.replicate (7 - ((msgBytes msg).drop off.val).length) 0 ++ [BitVec.ofNat 8 msg.length]) := by
    rw [← last_word _ _ hR]
    simp only [last_post1, i6_post1, i3_post, cast64_bv, i2_post, i5_post, cast64_usize_bv]
    rw [List.take_of_length_le (by simp [Slice.length] at *; omega)]
    rfl
  rw [r_post, hs, Spec.Siphash.absorb, pad_blocks, List.map_append, List.foldl_append, msgBytes_length, ← hoff]
  simp [folded, hlast]

theorem siphash_spec (key : Array U8 16#usize) (msg : Slice U8) (c d : Usize) :
    siphash key msg c d ⦃ r => bytes r = mac c.val d.val (bytes key) (msgBytes msg) ⦄ := by
  unfold siphash
  step*
  rw [r_post, __post1, __post, v_post, a_post]
  rfl

theorem siphash128_loop.spec (lo hi : Array U8 8#usize) (out : Array U8 16#usize) (i : Usize)
    (hi16 : i.val ≤ 16) (hinv : ∀ k < i.val, (out.val[k]!).bv = (bytes lo ++ bytes hi)[k]!) :
    siphash128_loop lo hi out i ⦃ r => ∀ k < 16, (r.val[k]!).bv = (bytes lo ++ bytes hi)[k]! ⦄ := by
  unfold siphash128_loop
  split
  · split
    all_goals
      step*
      intro k hk
      subst a_post
      by_cases hki : k = i.val
      · subst hki
        simp_lists
        rw [i1_post]
        all_goals simp [x_post]
      · have := hinv k (by scalar_tac)
        simp_lists at this ⊢
        exact this
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 16 - i.val
decreasing_by all_goals (simp_wf; scalar_tac)

theorem siphash128_spec (key : Array U8 16#usize) (msg : Slice U8) (c d : Usize) :
    siphash128 key msg c d ⦃ r => bytes r = mac128 c.val d.val (bytes key) (msgBytes msg) ⦄ := by
  unfold siphash128
  step*
  step with siphash128_loop.spec as ⟨ r, hr ⟩
  have hcat : bytes r = bytes lo ++ bytes hi := by
    apply list_ext_getElem! (n := 16) (by simp [bytes]) (by simp [bytes])
    intro k hk
    rw [bytes_getElem! _ _ (by simpa using hk), hr k hk]
  rw [hcat, lo_post, hi_post, __post1, __post, s_post1]
  have e : (U64.bv 238#u64) = 0xee := rfl
  rw [e] at s_post
  simp only [mac128]
  rw [← a_post, ← v_post, ← s_post]
  congr 3
  rw [st_eq s]
  simp only [st, Array.make_val, List.map_cons, List.map_nil, List.getElem!_cons_zero,
    List.getElem!_cons_succ, i_post, i2_post1, i1_post, i3_post, i4_post]
  simp_lists
  simp

end verissl.siphash
