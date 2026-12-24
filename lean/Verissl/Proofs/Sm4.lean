import Verissl.Proofs.Sm3
import Verissl.Proofs.Md
import Verissl.Proofs.Bytes
import Verissl.Proofs.Keccak
import Verissl.Proofs.Chacha20
import Verissl.Spec.Sm4
open Aeneas Aeneas.Std Result

/-!
# SM4

Proofs that the Aeneas translation of `src/sm4.rs` computes `Spec.Sm4`: one block with the key
schedule (`encrypt_block_spec`, `decrypt_block_spec`) and ECB over a whole message (`ecb_encrypt_spec`,
`ecb_decrypt_spec`). The Rust keeps the four-word windows of the standard in `[u32; 4]` arrays, as
the spec does in four-element lists, so each loop is a fold of the spec's step. The S-box, FK and CK
tables are checked against the spec's by evaluation.
-/

namespace verissl.sm4
open Spec Spec.Sm4
open verissl.sha256 (words bytes msgBytes list_ext_getElem! words_getElem! pack_be byte_of_shr
  flatMap_wordToBE_getElem! flatMap_wordToBE_length)
open verissl.sha1 (rotl_bv)
open verissl.keccak (map_range_get)

theorem four {α} (l : List α) (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

theorem msg_get (b : Slice U8) (k : Nat) (hk : k < b.length) :
    (msgBytes b)[k]! = (b.val[k]'(by simpa [Slice.length] using hk)).bv := by
  have : k < b.val.length := by simpa [Slice.length] using hk
  simp [msgBytes, List.getElem?_eq_getElem this]

theorem mod_platform (a : Nat) (h : a < 256) : a % 2 ^ System.Platform.numBits = a := by
  apply Nat.mod_eq_of_lt
  have : 256 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> norm_num
  omega

/-! ### Tables -/

set_option maxRecDepth 10000 in
theorem SBOX_vals : SBOX.val.map (·.bv) = Spec.Sm4.SBOX := by unfold SBOX; decide +kernel

theorem SBOX_get (n : Nat) (hn : n < 256) : (SBOX.val[n]!).bv = Spec.Sm4.SBOX[n]! := by
  rw [← SBOX_vals]
  have : n < SBOX.val.length := by simp; omega
  simp [List.getElem?_eq_getElem this]

theorem FK_vals : words FK = Spec.Sm4.FK := by unfold FK; rfl

set_option maxRecDepth 10000 in
theorem CK_vals : words CK = (List.range 32).map Spec.Sm4.CK := by unfold CK; decide +kernel

theorem CK_get (n : Nat) (hn : n < 32) : (CK.val[n]!).bv = Spec.Sm4.CK n := by
  rw [← words_getElem! _ _ (by simpa using hn), CK_vals, map_range_get _ _ _ hn]

/-! ### Words and the round function -/

@[step] theorem load.spec (b : Slice U8) (off : Usize) (h : off.val + 4 ≤ b.length) :
    load b off ⦃ r => r.bv = wordBE (msgBytes b)[off.val]! (msgBytes b)[off.val + 1]!
      (msgBytes b)[off.val + 2]! (msgBytes b)[off.val + 3]! ⦄ := by
  unfold load
  step*
  rw [msg_get _ _ (by omega), msg_get _ _ (by omega), msg_get _ _ (by omega), msg_get _ _ (by omega)]
  simp only [UScalar.bv_or, UScalar.cast_bv_eq, *]
  exact pack_be _ _ _ _

theorem byte_index (x : U32) (n : Nat) (y : U32) (hy : y.val = x.val >>> n) (z : U8)
    (hz : z = UScalar.cast UScalarTy.U8 y) :
    (UScalar.cast UScalarTy.Usize z).val = (x.bv.extractLsb' n 8).toNat := by
  subst hz
  simp only [UScalar.cast_val_eq, BitVec.extractLsb'_toNat, hy]
  simp only [Nat.shiftRight_eq_div_pow, UScalarTy.numBits, Nat.reducePow]
  rw [mod_platform _ (Nat.mod_lt _ (by norm_num))]
  rfl

@[step] theorem tau.spec (x : U32) : tau x ⦃ r => r.bv = Spec.Sm4.tau x.bv ⦄ := by
  unfold tau
  step*
  have e0 : i1.val = (x.bv.extractLsb' 24 8).toNat := by
    rw [i1_post, UScalar.cast_val_eq]
    simp only [UScalarTy.numBits, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have hx : x.val < 2 ^ 32 := by scalar_tac
    have hi : i.val < 256 := by rw [i_post, Nat.shiftRight_eq_div_pow]; omega
    rw [mod_platform _ hi, i_post, Nat.shiftRight_eq_div_pow, show x.bv.toNat = x.val from rfl]
    omega
  have e1 : i4.val = (x.bv.extractLsb' 16 8).toNat := by
    rw [i4_post]; exact byte_index x 16 i2 (by simp [i2_post]) i3 i3_post
  have e2 : i7.val = (x.bv.extractLsb' 8 8).toNat := by
    rw [i7_post]; exact byte_index x 8 i5 (by simp [i5_post]) i6 i6_post
  have e3 : i9.val = (x.bv.extractLsb' 0 8).toNat := by
    rw [i9_post, i8_post, UScalar.cast_val_eq, UScalar.cast_val_eq]
    simp only [BitVec.extractLsb'_toNat, UScalarTy.numBits, Nat.reducePow, Nat.shiftRight_zero]
    rw [mod_platform _ (Nat.mod_lt _ (by norm_num))]
    simp
  have h0 : b0.bv = Spec.Sm4.SBOX[(x.bv.extractLsb' 24 8).toNat]! := by
    rw [b0_post, ← getElem!_pos, SBOX_get _ (by rw [e0]; omega), e0]
  have h1 : b1.bv = Spec.Sm4.SBOX[(x.bv.extractLsb' 16 8).toNat]! := by
    rw [b1_post, ← getElem!_pos, SBOX_get _ (by rw [e1]; omega), e1]
  have h2 : b2.bv = Spec.Sm4.SBOX[(x.bv.extractLsb' 8 8).toNat]! := by
    rw [b2_post, ← getElem!_pos, SBOX_get _ (by rw [e2]; omega), e2]
  have h3 : b3.bv = Spec.Sm4.SBOX[(x.bv.extractLsb' 0 8).toNat]! := by
    rw [b3_post, ← getElem!_pos, SBOX_get _ (by rw [e3]; omega), e3]
  simp only [UScalar.bv_or, UScalar.cast_bv_eq, i17_post1, i14_post1, i11_post1, i13_post1, i16_post1,
    i10_post, i12_post, i15_post, i18_post, h0, h1, h2, h3]
  refine (pack_be _ _ _ _).trans ?_
  rfl

@[step] theorem t.spec (x : U32) : t x ⦃ r => r.bv = T x.bv ⦄ := by
  unfold t T L ROTL
  step*
  simp [*, rotl_bv]

@[step] theorem t_key.spec (x : U32) : t_key x ⦃ r => r.bv = T' x.bv ⦄ := by
  unfold t_key T' L' ROTL
  step*
  simp [*, rotl_bv]

@[step] theorem round.spec (x : Array U32 4#usize) (rk : U32) :
    round x rk ⦃ r => words r = F (words x) rk.bv ⦄ := by
  obtain ⟨a, b, c, d, hs⟩ := four x.val (by simp)
  have hw : words x = [a.bv, b.bv, c.bv, d.bv] := by simp [words, hs]
  rw [hw]
  unfold round
  step*
  simp only [hs, List.getElem_cons_succ, List.getElem_cons_zero] at *
  subst_vars
  simp [words, F, *]

@[step] theorem key_step.spec (k : Array U32 4#usize) (i : Usize) (hi : i.val < 32) :
    key_step k i ⦃ r => words r = keyStep (words k) i.val ⦄ := by
  obtain ⟨a, b, c, d, hs⟩ := four k.val (by simp)
  have hw : words k = [a.bv, b.bv, c.bv, d.bv] := by simp [words, hs]
  rw [hw]
  unfold key_step
  step*
  have hc := CK_get i.val hi
  rw [getElem!_pos CK.val i.val (by simp; omega)] at hc
  simp only [hs, List.getElem_cons_succ, List.getElem_cons_zero] at *
  subst_vars
  simp [words, keyStep, *]

/-! ### The key schedule -/

theorem foldl_succ {α} (f : α → Nat → α) (x : α) (n : Nat) :
    (List.range (n + 1)).foldl f x = f ((List.range n).foldl f x) n := by
  simp [List.range_succ, List.foldl_append]

theorem key_schedule_loop.spec (K : List Word) (k : Array U32 4#usize) (rk : Array U32 32#usize) (i : Usize)
    (hi : i.val ≤ 32) (hk : words k = (List.range i.val).foldl keyStep K)
    (hinv : ∀ j < i.val, (rk.val[j]!).bv = ((List.range (j + 1)).foldl keyStep K)[3]!) :
    key_schedule_loop k rk i ⦃ r => ∀ j < 32, (r.val[j]!).bv = ((List.range (j + 1)).foldl keyStep K)[3]! ⦄ := by
  unfold key_schedule_loop
  split
  · let* ⟨ k1, hk1 ⟩ ← key_step.spec
    let* ⟨ i1, i1_post ⟩ ← Array.index_usize_spec
    let* ⟨ a, a_post ⟩ ← Array.update_spec
    let* ⟨ i2, i2_post ⟩ ← Usize.add_spec
    have hk1' : words k1 = (List.range (i.val + 1)).foldl keyStep K := by rw [hk1, hk, foldl_succ]
    step with key_schedule_loop.spec K k1 a i2 (by scalar_tac) (by rw [hk1', i2_post])
      (by
        intro j hj
        subst a_post
        by_cases hji : j = i.val
        · subst hji
          simp_lists
          rw [i1_post, ← getElem!_pos k1.val 3 (by simp), ← words_getElem! _ _ (by simp), hk1']
        · have := hinv j (by scalar_tac)
          simp_lists at this ⊢
          exact this)
    exact r_post j j_post
  · simp only [WP.spec_ok]
    intro j hj
    exact hinv j (by scalar_tac)
termination_by 32 - i.val
decreasing_by scalar_decr_tac

@[step] theorem key_schedule.spec (key : Array U8 16#usize) :
    key_schedule key ⦃ r => words r = roundKeys (bytes key) ⦄ := by
  unfold key_schedule
  step*
  have hK : words (Array.make 4#usize [i2, i5, i8, i11]) = K0 (bytes key) := by
    have f0 := congrArg (·[0]!) FK_vals
    have f1 := congrArg (·[1]!) FK_vals
    have f2 := congrArg (·[2]!) FK_vals
    have f3 := congrArg (·[3]!) FK_vals
    simp only [words_getElem! _ _ (by simp : (0 : Nat) < 4#usize.val), words_getElem! _ _ (by simp : (1 : Nat) < 4#usize.val),
      words_getElem! _ _ (by simp : (2 : Nat) < 4#usize.val), words_getElem! _ _ (by simp : (3 : Nat) < 4#usize.val)] at f0 f1 f2 f3
    simp only [K0, words, Array.make_val, List.map_cons, List.map_nil, UScalar.bv_xor, *, wordBEAt,
      verissl.chacha20.to_slice_msgBytes]
    simp [List.range_succ, Spec.Sm4.FK] at *
    simp [*]
  step with key_schedule_loop.spec (K0 (bytes key)) _ (Array.repeat 32#usize 0#u32) 0#usize (by simp)
    (by rw [hK]; rfl) (by simp) as ⟨ r, hr ⟩
  apply list_ext_getElem! (n := 32) (by simp [words]) (by simp [roundKeys])
  intro j hj
  rw [words_getElem! _ _ (by simpa using hj), hr j hj, roundKeys, map_range_get _ _ _ hj]

theorem reverse_loop.spec (rk out : Array U32 32#usize) (i : Usize) (hi : i.val ≤ 32)
    (hinv : ∀ j < i.val, (out.val[j]!).bv = (rk.val[31 - j]!).bv) :
    reverse_loop rk out i ⦃ r => ∀ j < 32, (r.val[j]!).bv = (rk.val[31 - j]!).bv ⦄ := by
  unfold reverse_loop
  split
  · step*
    intro j hj
    subst a_post
    by_cases hji : j = i.val
    · subst hji
      simp_lists [*]
    · have := hinv j (by scalar_tac)
      simp_lists at this ⊢
      exact this
  · simp only [WP.spec_ok]
    intro j hj
    exact hinv j (by scalar_tac)
termination_by 32 - i.val
decreasing_by scalar_decr_tac

@[step] theorem reverse.spec (rk : Array U32 32#usize) :
    reverse rk ⦃ r => words r = (words rk).reverse ⦄ := by
  unfold reverse
  step with reverse_loop.spec rk (Array.repeat 32#usize 0#u32) 0#usize (by simp) (by simp) as ⟨ r, hr ⟩
  apply list_ext_getElem! (n := 32) (by simp [words]) (by simp [words])
  intro j hj
  rw [words_getElem! _ _ (by simpa using hj), hr j hj, ← words_getElem! _ _ (by simp; omega)]
  have hl : (words rk).length = 32 := by simp [words]
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_reverse (by omega), hl]

/-! ### Output -/

abbrev storeSpec (y : Array U32 4#usize) : List Spec.Byte := (words y).flatMap wordToBE

theorem store_byte (y : Array U32 4#usize) (i b : Nat) (hi : i < 4) (hb : b < 4) :
    (storeSpec y)[4 * i + b]! = (wordToBE (y.val[i]!).bv)[b]! := by
  rw [storeSpec, flatMap_wordToBE_getElem! _ _ _ (by simp [words]; omega) hb,
    words_getElem! _ _ (by scalar_tac)]

theorem store_loop.spec (y : Array U32 4#usize) (out : Array U8 16#usize) (i : Usize)
    (hi : i.val ≤ 4) (hinv : ∀ k < 4 * i.val, (out.val[k]!).bv = (storeSpec y)[k]!) :
    store_loop y out i ⦃ r => ∀ k < 16, (r.val[k]!).bv = (storeSpec y)[k]! ⦄ := by
  unfold store_loop
  split
  · step*
    intro k hk
    by_cases hlt : k < 4 * i.val
    · have := hinv k hlt
      simp_lists [*] at this ⊢
      exact this
    · obtain ⟨b, rfl, hb⟩ : ∃ b, k = 4 * i.val + b ∧ b < 4 := ⟨k - 4 * i.val, by omega, by scalar_tac⟩
      rw [store_byte _ _ _ (by scalar_tac) hb]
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
termination_by 4 - i.val
decreasing_by scalar_decr_tac

@[step] theorem store.spec (y : Array U32 4#usize) :
    store y ⦃ r => bytes r = storeSpec y ⦄ := by
  unfold store
  step with store_loop.spec as ⟨ r, hr ⟩
  apply list_ext_getElem! (n := 16) (by simp [bytes])
    (by simp only [storeSpec, flatMap_wordToBE_length, words, List.length_map]; simp)
  intro k hk
  rw [← hr k hk]
  simp [bytes, List.getElem?_eq_getElem (show k < r.val.length by simp; omega)]

/-! ### One block -/

/-- `rounds rk i X` runs rounds `i … 31` on the window `X`. -/
def rounds (rk : List Word) (i : Nat) (X : List Word) : List Word :=
  (List.range' i (32 - i)).foldl (fun X j => F X rk[j]!) X

theorem rounds_succ (rk : List Word) (i : Nat) (hi : i < 32) (X : List Word) :
    rounds rk i X = rounds rk (i + 1) (F X rk[i]!) := by
  unfold rounds
  rw [show 32 - i = (32 - (i + 1)) + 1 by omega, List.range'_succ]
  rfl

theorem crypt_loop.spec (rk : Array U32 32#usize) (x : Array U32 4#usize) (i : Usize) (hi : i.val ≤ 32) :
    crypt_loop rk x i ⦃ r => words r = rounds (words rk) i.val (words x) ⦄ := by
  unfold crypt_loop
  split
  · step*
    rw [rounds_succ _ _ (by scalar_tac), words_getElem! _ _ (by scalar_tac), r_post, x1_post, i1_post]
    simp_lists [*]
  · step*
    rw [show i.val = 32 by scalar_tac]
    rfl
termination_by 32 - i.val
decreasing_by scalar_decr_tac

theorem block_word (M : List Spec.Byte) (off j : Nat) (hj : j < 4) (h : off + 16 ≤ M.length) :
    wordBEAt ((M.drop off).take 16) j = wordBE M[off + 4 * j]! M[off + 4 * j + 1]! M[off + 4 * j + 2]! M[off + 4 * j + 3]! := by
  have g : ∀ c < 4, ((M.drop off).take 16)[4 * j + c]! = M[off + 4 * j + c]! := by
    intro c hc
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
      List.getElem?_drop, show off + (4 * j + c) = off + 4 * j + c by omega]
  have g0 := g 0 (by omega)
  rw [wordBEAt, ← g 1 (by omega), ← g 2 (by omega), ← g 3 (by omega)]
  simp only [Nat.add_zero] at g0
  rw [g0]

@[step] theorem crypt.spec (rk : Array U32 32#usize) (data : Slice U8) (off : Usize)
    (h : off.val + 16 ≤ data.length) :
    crypt rk data off ⦃ r => bytes r = Spec.Sm4.crypt (words rk) (((msgBytes data).drop off.val).take 16) ⦄ := by
  unfold crypt
  step*
  step with crypt_loop.spec as ⟨ x, hx ⟩
  step*
  have hm : (msgBytes data).length = data.length := by simp
  have hX : (List.range 4).map (wordBEAt (((msgBytes data).drop off.val).take 16)) =
      words (Array.make 4#usize [i, i2, i4, i6]) := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
      words, Array.make_val, List.cons_append, List.nil_append]
    rw [block_word _ _ 0 (by omega) (by omega), block_word _ _ 1 (by omega) (by omega),
      block_word _ _ 2 (by omega) (by omega), block_word _ _ 3 (by omega) (by omega)]
    simp only [i_post, i2_post, i4_post, i6_post, i1_post, i3_post, i5_post]
    norm_num [Nat.add_assoc]
  have hfold : (List.range 32).foldl (fun X j => F X (words rk)[j]!)
      ((List.range 4).map (wordBEAt (((msgBytes data).drop off.val).take 16))) = words x := by
    rw [hx, hX, rounds, List.range_eq_range']
  simp only [Spec.Sm4.crypt]
  rw [hfold, r_post, words_getElem! _ 3 (by simp), words_getElem! _ 2 (by simp), words_getElem! _ 1 (by simp),
    words_getElem! _ 0 (by simp), getElem!_pos x.val 3 (by simp), getElem!_pos x.val 2 (by simp),
    getElem!_pos x.val 1 (by simp), getElem!_pos x.val 0 (by simp), ← i7_post, ← i8_post, ← i9_post, ← i10_post]
  simp [storeSpec, words]

theorem take_all (M : List Spec.Byte) (h : M.length = 16) : (M.drop 0).take 16 = M := by
  simp [List.take_of_length_le (by omega : M.length ≤ 16)]

/-- **One SM4 block encrypts as the standard says.** -/
theorem encrypt_block_spec (key block : Array U8 16#usize) :
    encrypt_block key block ⦃ r => bytes r = Spec.Sm4.encrypt (bytes key) (bytes block) ⦄ := by
  unfold encrypt_block
  step*
  rw [r_post, a_post, s_post, verissl.chacha20.to_slice_msgBytes, Spec.Sm4.encrypt, take_all _ (by simp)]

/-- **One SM4 block decrypts as the standard says.** -/
theorem decrypt_block_spec (key block : Array U8 16#usize) :
    decrypt_block key block ⦃ r => bytes r = Spec.Sm4.decrypt (bytes key) (bytes block) ⦄ := by
  unfold decrypt_block
  step*
  rw [r_post, a1_post, a_post, s_post, verissl.chacha20.to_slice_msgBytes, Spec.Sm4.decrypt, take_all _ (by simp)]

/-! ### ECB -/

theorem blocks_take_all (M : List Spec.Byte) : blocks 16 (M.take (16 * (M.length / 16))) = blocks 16 M := by
  unfold blocks
  have hl : (M.take (16 * (M.length / 16))).length = 16 * (M.length / 16) := by
    simp only [List.length_take]; omega
  rw [hl, Nat.mul_div_cancel_left _ (by omega)]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  rw [List.drop_take, List.take_take]
  congr 1
  have : 16 * i + 16 ≤ 16 * (M.length / 16) := by omega
  omega

theorem ecb_loop.spec (rk : Array U32 32#usize) (data : Slice U8) (out : alloc.vec.Vec U8) (n i : Usize)
    (hn : n.val = data.length / 16) (hi : i.val ≤ n.val)
    (hout : out.val.map (·.bv) =
      (blocks 16 ((msgBytes data).take (16 * i.val))).flatMap (Spec.Sm4.crypt (words rk)))
    (hlen : out.val.length = 16 * i.val) :
    ecb_loop rk data out n i ⦃ r => r.val.map (·.bv) =
      (blocks 16 ((msgBytes data).take (16 * n.val))).flatMap (Spec.Sm4.crypt (words rk)) ⦄ := by
  unfold ecb_loop
  split
  · have hlt : i.val < n.val := by scalar_tac
    have hb : 16 * i.val + 16 ≤ data.length := by omega
    have hmax : data.length ≤ Usize.max := by scalar_tac
    let* ⟨ i1, i1_post ⟩ ← Usize.mul_spec
    let* ⟨ a, a_post ⟩ ← crypt.spec
    step as ⟨ s, s_post ⟩
    let* ⟨ out1, out1_post ⟩ ← verissl.bytes.append.spec
    let* ⟨ i2, i2_post ⟩ ← Usize.add_spec
    have ha : a.val.length = 16 := by simp
    step with ecb_loop.spec rk data out1 n i2 hn (by scalar_tac)
      (by
        rw [out1_post, i2_post, show 16 * (i.val + 1) = 16 * i.val + 16 by ring,
          verissl.md.blocks_take_succ _ _ (by omega) (by simp; scalar_tac)]
        simp only [List.map_append, hout, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        rw [i1_post] at a_post
        rw [← a_post, s_post]
        simp [bytes, Array.to_slice])
      (by rw [out1_post, i2_post, s_post]; simp only [List.length_append, hlen]; simp [Array.to_slice] <;> omega)
    assumption
  · simp only [WP.spec_ok]
    rw [show n.val = i.val by scalar_tac]
    exact hout
termination_by n.val - i.val
decreasing_by scalar_decr_tac

@[step] theorem ecb.spec (rk : Array U32 32#usize) (data : Slice U8) :
    ecb rk data ⦃ r => r.val.map (·.bv) = (blocks 16 (msgBytes data)).flatMap (Spec.Sm4.crypt (words rk)) ⦄ := by
  unfold ecb
  step*
  step with ecb_loop.spec rk data (alloc.vec.Vec.new U8) n 0#usize (by scalar_tac) (by simp)
    (by simp [blocks]) (by simp) as ⟨ r, hr ⟩
  rw [hr, show n.val = (msgBytes data).length / 16 by simp [n_post, Slice.len, Slice.length], blocks_take_all]

/-- **SM4-ECB encryption is correct** for every key and message (a partial last block is ignored). -/
theorem ecb_encrypt_spec (key : Array U8 16#usize) (data : Slice U8) :
    ecb_encrypt key data ⦃ r => r.val.map (·.bv) = Spec.Sm4.ecbEncrypt (bytes key) (msgBytes data) ⦄ := by
  unfold ecb_encrypt
  step*
  rw [r_post, a_post]
  rfl

/-- **SM4-ECB decryption is correct** for every key and message (a partial last block is ignored). -/
theorem ecb_decrypt_spec (key : Array U8 16#usize) (data : Slice U8) :
    ecb_decrypt key data ⦃ r => r.val.map (·.bv) = Spec.Sm4.ecbDecrypt (bytes key) (msgBytes data) ⦄ := by
  unfold ecb_decrypt
  step*
  rw [r_post, a1_post, a_post]
  rfl

end verissl.sm4
