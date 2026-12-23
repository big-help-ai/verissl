import Verissl.Proofs.Md5
import Verissl.Proofs.Bytes
import Verissl.Proofs.Keccak
import Verissl.Spec.Blake2b
open Aeneas Aeneas.Std Result

/-!
# BLAKE2b

Proofs that the Aeneas translation of `src/blake2b.rs` computes `Spec.Blake2b.hash` for every key
of at most 128 bytes, salt, personalization, output length up to 64 and message, ending in
`blake2b_spec`. The structure is the BLAKE2s proof's (`Proofs/Blake2s.lean`) on 64-bit words:
message words are read with Poly1305's proven `load_le`, and the output is cut with
`bytes.append_prefix`.
-/

namespace verissl.blake2b
open Spec Spec.Blake2b
open verissl.sha256 (bytes msgBytes list_ext_getElem! bytes_getElem! getElem!_append')
open verissl.siphash (wadd_bv cast64_bv)
open verissl.keccak (map_range_get flatMap_get flatMap_length_const setWidth_shift)

/-- The words as the spec sees them. -/
abbrev words {n : Usize} (s : Array U64 n) : List W := s.val.map (·.bv)

theorem words_getElem! {n : Usize} (s : Array U64 n) (j : Nat) (hj : j < n.val) :
    (words s)[j]! = (s.val[j]!).bv := by
  have : j < s.val.length := by simp [hj]
  simp [words, List.getElem?_eq_getElem this]

theorem words_get (s : Array U64 16#usize) (k : Nat) (hk : k < 16) :
    (words s)[k]! = (s.val[k]'(by simp; omega)).bv := by
  simp [words, List.getElem?_eq_getElem (show k < s.val.length by simp; omega)]

theorem rotr_bv (x : U64) (n : U32) : (core.num.U64.rotate_right x n).bv = x.bv.rotateRight n.val := rfl

@[step] theorem mix.spec (a b c d x y : U64) :
    mix a b c d x y ⦃ r =>
      (r.1.bv, r.2.1.bv, r.2.2.1.bv, r.2.2.2.bv) = Spec.Blake2b.mix a.bv b.bv c.bv d.bv x.bv y.bv ⦄ := by
  unfold mix Spec.Blake2b.mix ROTR
  step*
  subst_vars
  simp [rotr_bv, *]

@[step] theorem g.spec (v : Array U64 16#usize) (a b c d : Usize) (x y : U64)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    g v a b c d x y ⦃ r => words r = G (words v) a.val b.val c.val d.val x.bv y.bv ⦄ := by
  unfold g
  step*
  subst_vars
  simp only [G, words_get v _ ha, words_get v _ hb, words_get v _ hc, words_get v _ hd]
  rw [← va_post]
  simp [words, List.map_set]

/-- The message words in σ[i mod 10] order. -/
def permuted (m : List W) (i : Nat) : List W :=
  (List.range 16).map fun k => m[(Spec.Blake2b.SIGMA[i % 10]!)[k]!]!

/-- The column half and the diagonal half of a round, with the permuted words `p`. -/
def cols (v p : List W) : List W :=
  let v := G v 0 4 8 12 p[0]! p[1]!
  let v := G v 1 5 9 13 p[2]! p[3]!
  let v := G v 2 6 10 14 p[4]! p[5]!
  G v 3 7 11 15 p[6]! p[7]!

def diags (v p : List W) : List W :=
  let v := G v 0 5 10 15 p[8]! p[9]!
  let v := G v 1 6 11 12 p[10]! p[11]!
  let v := G v 2 7 8 13 p[12]! p[13]!
  G v 3 4 9 14 p[14]! p[15]!

theorem round_eq (v m : List W) (i : Nat) : round v m i = diags (cols v (permuted m i)) (permuted m i) := by
  simp [round, cols, diags, permuted]

@[step] theorem columns.spec (v p : Array U64 16#usize) :
    columns v p ⦃ r => words r = cols (words v) (words p) ⦄ := by
  unfold columns
  step*
  simp only [cols, *]
  simp [words]

@[step] theorem diagonals.spec (v p : Array U64 16#usize) :
    diagonals v p ⦃ r => words r = diags (words v) (words p) ⦄ := by
  unfold diagonals
  step*
  simp only [diags, *]
  simp [words]

/-! ### The message permutation -/

set_option maxRecDepth 20000 in
theorem SIGMA_vals : SIGMA.val.map (·.val) = Spec.Blake2b.SIGMA.flatten := by unfold SIGMA; rfl

theorem sigma_facts : ∀ i : Fin 10, ∀ k : Fin 16,
    Spec.Blake2b.SIGMA.flatten[16 * i.val + k.val]! = (Spec.Blake2b.SIGMA[i.val]!)[k.val]! ∧
      (Spec.Blake2b.SIGMA[i.val]!)[k.val]! < 16 := by
  decide +kernel

theorem permute_loop.spec (m : Array U64 16#usize) (s : Usize) (p : Array U64 16#usize) (k : Usize)
    (i : Nat) (hi : i < 10) (hs : s.val = 16 * i) (hk : k.val ≤ 16)
    (hinv : ∀ j < k.val, (p.val[j]!).bv = (words m)[(Spec.Blake2b.SIGMA[i]!)[j]!]!) :
    permute_loop m s p k ⦃ r => ∀ j < 16, (r.val[j]!).bv = (words m)[(Spec.Blake2b.SIGMA[i]!)[j]!]! ⦄ := by
  unfold permute_loop
  split
  · obtain ⟨h1, h2⟩ := sigma_facts ⟨i, hi⟩ ⟨k.val, by scalar_tac⟩
    simp only at h1 h2
    let* ⟨ i0, i0_post ⟩ ← Usize.add_spec
    let* ⟨ i1, i1_post ⟩ ← Array.index_usize_spec
    have hi1 : i1.val = (Spec.Blake2b.SIGMA[i]!)[k.val]! := by
      have := congrArg (·[16 * i + k.val]!) SIGMA_vals
      have hi0 : i0.val = 16 * i + k.val := by rw [i0_post, hs]
      rw [← h1, ← this, i1_post]
      simp [hi0, List.getElem?_eq_getElem (show 16 * i + k.val < SIGMA.val.length by scalar_tac)]
    let* ⟨ i2, i2_post ⟩ ← Array.index_usize_spec
    let* ⟨ a, a_post ⟩ ← Array.update_spec
    let* ⟨ k1, k1_post ⟩ ← Usize.add_spec
    step with permute_loop.spec m s a k1 i hi hs as ⟨ r, hr ⟩
    · intro j hj
      subst a_post
      by_cases hjk : j = k.val
      · subst hjk
        simp_lists
        rw [i2_post]
        simp [hi1]
      · have := hinv j (by scalar_tac)
        simp_lists at this ⊢
        exact this
    · rename_i j hj; exact hr j hj
  · simp only [WP.spec_ok]
    intro j hj
    exact hinv j (by scalar_tac)
termination_by 16 - k.val
decreasing_by scalar_decr_tac

@[step] theorem permute.spec (m : Array U64 16#usize) (r : Usize) :
    permute m r ⦃ p => words p = permuted (words m) r.val ⦄ := by
  unfold permute
  step*
  step with permute_loop.spec m s _ 0#usize (r.val % 10) (by omega) (by scalar_tac) (by simp)
    (by simp) as ⟨ p, hp ⟩
  apply list_ext_getElem! (n := 16) (by simp [words]) (by simp [permuted])
  intro j hj
  rw [words_getElem! _ _ (by scalar_tac), hp j hj]
  simp [permuted, hj]

/-! ### The compression function -/

theorem message_loop.spec (block : Array U8 128#usize) (m : Array U64 16#usize) (i : Usize)
    (hi : i.val ≤ 16) (hinv : ∀ j < i.val, (m.val[j]!).bv = (words16 (bytes block))[j]!) :
    message_loop block m i ⦃ r => ∀ j < 16, (r.val[j]!).bv = (words16 (bytes block))[j]! ⦄ := by
  unfold message_loop
  split
  · step*
    intro j hj
    subst a_post
    by_cases hji : j = i.val
    · subst hji
      simp_lists
      simp only [i3_post, cast64_bv, i2_post, i1_post, s_post, chacha20.to_slice_msgBytes]
      simp only [words16, map_range_get _ _ _ (show i.val < 16 by scalar_tac), word64At]
    · have := hinv j (by scalar_tac)
      simp_lists at this ⊢
      exact this
  · simp only [WP.spec_ok]
    intro j hj
    exact hinv j (by scalar_tac)
termination_by 16 - i.val
decreasing_by scalar_decr_tac

@[step] theorem message.spec (block : Array U8 128#usize) :
    message block ⦃ m => words m = words16 (bytes block) ⦄ := by
  unfold message
  step with message_loop.spec as ⟨ m, hm ⟩
  apply list_ext_getElem! (n := 16) (by simp [words]) (by simp [words16])
  intro j hj
  rw [words_getElem! _ _ (by scalar_tac), hm j hj]

/-- The work vector at the start of F. -/
def startV (h : List W) (t : Nat) (f : Bool) : List W :=
  let v := h ++ Spec.Blake2b.IV
  let v := v.set 12 (v[12]! ^^^ BitVec.ofNat 64 t)
  let v := v.set 13 (v[13]! ^^^ BitVec.ofNat 64 (t / 2 ^ 64))
  if f then v.set 14 (v[14]! ^^^ 0xffffffffffffffff) else v

@[step] theorem start.spec (h : Array U64 8#usize) (t : U64) (last : Bool) :
    start h t last ⦃ v => words v = startV (words h) t.val last ⦄ := by
  obtain ⟨a, b, c, d, e, f, g, k, hs⟩ := verissl.sha256.List.eight h.val (by simp)
  have hw : words h = [a.bv, b.bv, c.bv, d.bv, e.bv, f.bv, g.bv, k.bv] := by simp [words, hs]
  have ht : t.val / 2 ^ 64 = 0 := Nat.div_eq_of_lt (by scalar_tac)
  have htv : BitVec.ofNat 64 t.val = t.bv := by apply BitVec.eq_of_toNat_eq; simp
  rw [hw]
  unfold start
  cases last
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    step*
    simp only [hs, List.getElem_cons_succ, List.getElem_cons_zero] at *
    simp only [startV, Spec.Blake2b.IV, words, Array.make_val, List.map_cons, List.map_nil, *,
      UScalar.bv_xor, blake2b.IV]
    simp

/-- Rounds `r … 11` on the work vector. -/
def rounds (m : List W) (r : Nat) (v : List W) : List W :=
  (List.range' r (12 - r)).foldl (fun v i => round v m i) v

theorem rounds_succ (m : List W) (r : Nat) (hr : r < 12) (v : List W) :
    rounds m r v = rounds m (r + 1) (round v m r) := by
  unfold rounds
  rw [show 12 - r = (12 - (r + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]

theorem compress_loop0.spec (m v : Array U64 16#usize) (r : Usize) (hr : r.val ≤ 12) :
    compress_loop0 m v r ⦃ res => words res = rounds (words m) r.val (words v) ⦄ := by
  unfold compress_loop0
  split
  · step*
    rw [res_post, v1_post, a_post, p_post, ← round_eq, rounds_succ _ r.val (by scalar_tac) (words v), r1_post]
  · step*
    rw [show r.val = 12 by scalar_tac]
    rfl
termination_by 12 - r.val
decreasing_by scalar_decr_tac

theorem compress_loop1.spec (h : Array U64 8#usize) (v : Array U64 16#usize) (out : Array U64 8#usize)
    (i : Usize) (hi : i.val ≤ 8)
    (hinv : ∀ k < i.val, (out.val[k]!).bv = (h.val[k]!).bv ^^^ (v.val[k]!).bv ^^^ (v.val[k + 8]!).bv) :
    compress_loop1 h v out i ⦃ r =>
      ∀ k < 8, (r.val[k]!).bv = (h.val[k]!).bv ^^^ (v.val[k]!).bv ^^^ (v.val[k + 8]!).bv ⦄ := by
  unfold compress_loop1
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
termination_by 8 - i.val
decreasing_by scalar_decr_tac

@[step] theorem compress.spec (h : Array U64 8#usize) (block : Array U8 128#usize) (t : U64) (last : Bool) :
    compress h block t last ⦃ r => words r = F (words h) (words16 (bytes block)) t.val last ⦄ := by
  unfold compress
  step*
  step with compress_loop0.spec as ⟨ v1, hv1 ⟩
  step with compress_loop1.spec as ⟨ r, hr ⟩
  have hv : (List.range 12).foldl (fun v i => round v (words16 (bytes block)) i)
      (startV (words h) t.val last) = words v1 := by
    rw [hv1, rounds, List.range_eq_range', m_post, v_post]
  have hF : F (words h) (words16 (bytes block)) t.val last =
      (List.range 8).map fun i => (words h)[i]! ^^^ (words v1)[i]! ^^^ (words v1)[i + 8]! := by
    rw [← hv]; rfl
  rw [hF]
  apply list_ext_getElem! (n := 8) (by simp [words]) (by simp)
  intro k hk
  rw [words_getElem! _ _ (by scalar_tac), hr k hk]
  simp [words, hk, List.getElem?_eq_getElem (show k + 8 < v1.val.length by simp; omega)]
  rfl

/-! ### The parameter block and the last block -/

theorem cast64_usize_bv (x : Usize) (_hx : x.val < 2 ^ 64) : (UScalar.cast UScalarTy.U64 x).bv = BitVec.ofNat 64 x.val := by
  apply BitVec.eq_of_toNat_eq
  simp [UScalar.cast_val_eq]

theorem salt_word (b : Array U8 16#usize) (off : Nat) (x : U128)
    (hx : x.val = leBytesToNum (((msgBytes (Array.to_slice b)).drop off).take 8)) (i : Nat) (hi : off = 8 * i) :
    (UScalar.cast UScalarTy.U64 x).bv = word64At (bytes b) i := by
  rw [cast64_bv, hx, chacha20.to_slice_msgBytes, word64At, hi]

@[step] theorem init.spec (kk nn : Usize) (salt personal : Array U8 16#usize) (hk : kk.val < 2 ^ 64)
    (hn : nn.val < 2 ^ 64) :
    init kk nn salt personal ⦃ r => words r = Spec.Blake2b.init kk.val nn.val (bytes salt) (bytes personal) ⦄ := by
  unfold init
  step*
  simp only [Spec.Blake2b.init, Spec.Blake2b.IV, words, Array.make_val, List.map_cons, List.map_nil,
    cast64_usize_bv _ hk, cast64_usize_bv _ hn, blake2b.IV, *]
  simp only [salt_word salt 0 i11 (by rw [i11_post, s_post]) 0 rfl, salt_word salt 8 i15 (by rw [i15_post, s1_post]) 1 rfl,
    salt_word personal 0 i19 (by rw [i19_post, s2_post]) 0 rfl, salt_word personal 8 i23 (by rw [i23_post, s3_post]) 1 rfl]
  simp
  simp only [← BitVec.xor_assoc]
  rfl

theorem last_block_loop.spec (data : Slice U8) (off : Usize) (b : Array U8 128#usize) (i : Usize)
    (hoff : off.val ≤ data.length) (hrem : data.length - off.val ≤ 128) (hi : i.val ≤ data.length - off.val)
    (hinv : ∀ k < 128, (b.val[k]!).bv = if k < i.val then (msgBytes data)[off.val + k]! else 0) :
    last_block_loop data off b i ⦃ r =>
      ∀ k < 128, (r.val[k]!).bv = if k < data.length - off.val then (msgBytes data)[off.val + k]! else 0 ⦄ := by
  unfold last_block_loop
  step*
  · intro k hk
    subst a_post
    by_cases hki : k = i.val
    · subst hki
      simp_lists
      simp [*, show i.val < data.length - off.val by scalar_tac]
    · have := hinv k hk
      simp_lists at this ⊢
      rw [this]
      by_cases hlt : k < i.val
      · simp [hlt, show k < i5.val by scalar_tac]
      · simp [hlt, show ¬ k < i5.val by scalar_tac]
  · intro k hk
    rw [hinv k hk, show i.val = data.length - off.val by scalar_tac]
termination_by data.length - off.val - i.val
decreasing_by scalar_decr_tac

@[step] theorem last_block.spec (data : Slice U8) (off : Usize) (hoff : off.val ≤ data.length)
    (hrem : data.length - off.val ≤ 128) :
    last_block data off ⦃ r =>
      bytes r = (msgBytes data).drop off.val ++ List.replicate (128 - (data.length - off.val)) 0 ⦄ := by
  unfold last_block
  step with last_block_loop.spec as ⟨ r, hr ⟩
  · intro k hk; simp only [md.zeros_get]; simp
  have hlen : ((msgBytes data).drop off.val).length = data.length - off.val := by
    simp [msgBytes, Slice.length]
  have hl : ((msgBytes data).drop off.val ++ List.replicate (128 - (data.length - off.val)) 0).length = 128 := by
    simp only [List.length_append, hlen, List.length_replicate]; omega
  apply list_ext_getElem! (n := 128) (by simp [bytes]) hl
  intro k hk
  rw [bytes_getElem! _ _ (by simpa using hk), hr k hk, getElem!_append', hlen]
  by_cases hlt : k < data.length - off.val
  · simp only [hlt, ite_true]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  · simp only [hlt, ite_false]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_replicate,
      show k - (data.length - off.val) < 128 - (data.length - off.val) by omega]

/-! ### The data blocks -/

theorem load_block_loop.spec (msg : Slice U8) (off : Usize) (block : Array U8 128#usize) (i : Usize)
    (hoff : off.val + 128 ≤ msg.length) (hi : i.val ≤ 128)
    (hinv : ∀ k < i.val, (block.val[k]!).bv = (msgBytes msg)[off.val + k]!) :
    load_block_loop msg off block i ⦃ r =>
      ∀ k < 128, (r.val[k]!).bv = (msgBytes msg)[off.val + k]! ⦄ := by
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
termination_by 128 - i.val
decreasing_by scalar_decr_tac

@[step] theorem load_block.spec (msg : Slice U8) (off : Usize) (hoff : off.val + 128 ≤ msg.length) :
    load_block msg off ⦃ r => bytes r = ((msgBytes msg).drop off.val).take 128 ⦄ := by
  unfold load_block
  step with load_block_loop.spec as ⟨ r, hr ⟩
  apply list_ext_getElem! (n := 128) (by simp [bytes]) (by simp [msgBytes]; scalar_tac)
  intro k hk
  rw [bytes_getElem! _ _ (by simpa using hk), hr k hk]
  simp [hk, List.getElem?_drop, List.getElem!_eq_getElem?_getD]

/-- The number of blocks of `n` bytes of data (at least one). -/
def ddOf (n : Nat) : Nat := if n = 0 then 1 else (n + 127) / 128

/-- The data padded with zeros to `ddOf` whole blocks. -/
def padD (D : List Spec.Byte) : List Spec.Byte := D ++ List.replicate (128 * ddOf D.length - D.length) 0

/-- The compression of every block but the last, as the spec folds it. -/
def stepB (D : List Spec.Byte) (h : List W) (i : Nat) : List W :=
  F h (words16 (blocks 128 (padD D))[i]!) (128 * (i + 1)) false

/-- Everything `hash` does to the data after the parameter block. -/
def absorbSpec (H : List W) (D : List Spec.Byte) : List W :=
  F ((List.range (ddOf D.length - 1)).foldl (stepB D) H)
    (words16 (blocks 128 (padD D))[ddOf D.length - 1]!) D.length true

theorem padD_length (D : List Spec.Byte) : (padD D).length = 128 * ddOf D.length := by
  simp only [padD, ddOf, List.length_append, List.length_replicate]
  split <;> omega

theorem blocks_padD (D : List Spec.Byte) (i : Nat) (hi : i < ddOf D.length) :
    (blocks 128 (padD D))[i]! = ((padD D).drop (128 * i)).take 128 := by
  simp only [blocks, padD_length]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem block_full (D : List Spec.Byte) (i : Nat) (hi : i + 1 < ddOf D.length) :
    (blocks 128 (padD D))[i]! = (D.drop (128 * i)).take 128 := by
  have h64 : 128 * i + 128 ≤ D.length := by simp only [ddOf] at hi; split at hi <;> omega
  rw [blocks_padD _ _ (by omega), padD, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

theorem block_last (D : List Spec.Byte) :
    (blocks 128 (padD D))[ddOf D.length - 1]! =
      D.drop (128 * (ddOf D.length - 1)) ++ List.replicate (128 - (D.length - 128 * (ddOf D.length - 1))) 0 := by
  have hd : 0 < ddOf D.length := by simp only [ddOf]; split <;> omega
  have hle : 128 * (ddOf D.length - 1) ≤ D.length := by simp only [ddOf]; split <;> omega
  have hgt : D.length ≤ 128 * ddOf D.length := by simp only [ddOf]; split <;> omega
  rw [blocks_padD _ _ (by omega), padD, List.drop_append_of_le_length hle, List.take_append,
    List.take_of_length_le (show (D.drop _).length ≤ 128 by simp; omega), List.take_replicate]
  congr 2
  simp
  omega

theorem cast64_usize_val (x : Usize) (hx : x.val < 2 ^ 64) : (UScalar.cast UScalarTy.U64 x).val = x.val := by
  simp [UScalar.cast_val_eq]; omega

theorem absorb_loop.spec (H : List W) (data : Slice U8) (dd : Usize) (s : Array U64 8#usize) (i : Usize)
    (hdd : dd.val = ddOf data.length) (hi : i.val + 1 ≤ dd.val) (hlen : data.length + 127 ≤ Usize.max)
    (h64 : data.length + 128 < 2 ^ 64)
    (hs : words s = (List.range i.val).foldl (stepB (msgBytes data)) H) :
    absorb_loop data dd s i ⦃ r =>
      words r = (List.range (dd.val - 1)).foldl (stepB (msgBytes data)) H ⦄ := by
  unfold absorb_loop
  let* ⟨ i1, i1_post ⟩ ← Usize.add_spec
  spec_split
  · have hb : 128 * i.val + 128 ≤ data.length := by
      have : i1.val < dd.val := by scalar_tac
      simp only [ddOf] at hdd; split at hdd <;> omega
    let* ⟨ i2, i2_post ⟩ ← Usize.mul_spec
    let* ⟨ a, a_post ⟩ ← load_block.spec
    let* ⟨ i3, i3_post ⟩ ← Usize.mul_spec
    let* ⟨ i4, i4_post ⟩ ← UScalar.cast.step_spec
    let* ⟨ s1, s1_post ⟩ ← compress.spec
    have hs1 : words s1 = (List.range i1.val).foldl (stepB (msgBytes data)) H := by
      rw [s1_post, i1_post, List.range_succ, List.foldl_append, ← hs, a_post, i4_post,
        cast64_usize_val _ (by scalar_tac), i3_post, i1_post, i2_post]
      simp only [List.foldl_cons, List.foldl_nil, stepB]
      rw [block_full _ _ (by simp [msgBytes, Slice.length] at hdd ⊢; scalar_tac)]
    step with absorb_loop.spec H data dd s1 i1 hdd (by scalar_tac) hlen h64 hs1 as ⟨ r, hr ⟩
    exact hr
  · simp only [step_simps]
    rw [hs, show dd.val - 1 = i.val by scalar_tac]
termination_by dd.val - i.val
decreasing_by scalar_decr_tac

@[step] theorem absorb.spec (h : Array U64 8#usize) (data : Slice U8)
    (hlen : data.length + 127 ≤ Usize.max) (h64 : data.length + 128 < 2 ^ 64) :
    absorb h data ⦃ r => words r = absorbSpec (words h) (msgBytes data) ⦄ := by
  unfold absorb
  have hn : (msgBytes data).length = data.length := by simp [msgBytes, Slice.length]
  have hlen' : data.len.val = data.length := by simp [Slice.length]
  simp only [step_simps]
  by_cases hz : data.len = 0#usize
  · simp only [hz, ↓reduceIte]
    have hl0 : data.length = 0 := by rw [← hlen', hz]; rfl
    have hdd : (1#usize).val = ddOf data.length := by simp [ddOf, hl0]
    step with absorb_loop.spec (words h) data 1#usize h 0#usize hdd (by simp) hlen h64 (by simp) as ⟨ s, hs ⟩
    let* ⟨ i1, i1_post, i1_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i2, i2_post ⟩ ← Usize.mul_spec
    have hb : 128 * i1.val ≤ data.length ∧ data.length - 128 * i1.val ≤ 128 := by
      rw [i1_post]; simp only [ddOf] at hdd; split at hdd <;> scalar_tac
    step with last_block.spec data i2 (by scalar_tac) (by scalar_tac) as ⟨ a, a_post ⟩
    let* ⟨ i4, i4_post ⟩ ← UScalar.cast.step_spec
    step with compress.spec as ⟨ r, r_post ⟩
    rw [r_post, hs, a_post, i4_post, cast64_usize_val _ (by scalar_tac), absorbSpec, block_last, hn,
      i2_post, i1_post, ← hdd]
    simp only [Slice.length] at hl0
    simp [hl0]
  · simp only [hz, ↓reduceIte]
    let* ⟨ x, x_post ⟩ ← Usize.add_spec
    let* ⟨ dd, dd_post ⟩ ← Usize.div_spec
    have hdd : dd.val = ddOf data.length := by
      have : data.length ≠ 0 := by intro h0; apply hz; scalar_tac
      rw [dd_post, x_post, ddOf, hlen']
      simp [this]
    step with absorb_loop.spec (words h) data dd h 0#usize hdd (by simp [ddOf] at hdd; split at hdd <;> scalar_tac)
      hlen h64 (by simp) as ⟨ s, hs ⟩
    let* ⟨ i1, i1_post, i1_post1 ⟩ ← Usize.sub_spec
    let* ⟨ i2, i2_post ⟩ ← Usize.mul_spec
    have hb : 128 * i1.val ≤ data.length ∧ data.length - 128 * i1.val ≤ 128 := by
      rw [i1_post]; simp only [ddOf] at hdd; split at hdd <;> scalar_tac
    step with last_block.spec data i2 (by scalar_tac) (by scalar_tac) as ⟨ a, a_post ⟩
    let* ⟨ i4, i4_post ⟩ ← UScalar.cast.step_spec
    step with compress.spec as ⟨ r, r_post ⟩
    rw [r_post, hs, a_post, i4_post, cast64_usize_val _ (by scalar_tac), absorbSpec, block_last, hn,
      i2_post, i1_post, ← hdd]
    simp [hlen']

/-! ### Output and the whole function -/

abbrev leSpec (state : Array U64 8#usize) : List Spec.Byte := (words state).flatMap u64ToLE

theorem le_get (state : Array U64 8#usize) (p : Nat) (hp : p < 64) :
    (leSpec state)[p]! = (state.val[p / 8]!).bv.extractLsb' (8 * (p % 8)) 8 := by
  have h := flatMap_get u64ToLE 8 (by simp [u64ToLE]) (words state) (p / 8) (p % 8) (by simp; omega) (by omega)
  rw [show 8 * (p / 8) + p % 8 = p by omega] at h
  rw [leSpec, h, u64ToLE, map_range_get _ _ _ (by omega), words_getElem! _ _ (by simp; omega)]

theorem le_bytes_loop.spec (state : Array U64 8#usize) (out : Array U8 64#usize) (k : Usize)
    (hk : k.val ≤ 64) (hinv : ∀ j < k.val, (out.val[j]!).bv = (leSpec state)[j]!) :
    le_bytes_loop state out k ⦃ r => ∀ j < 64, (r.val[j]!).bv = (leSpec state)[j]! ⦄ := by
  unfold le_bytes_loop
  split
  · step*
    intro j hj
    subst a_post
    by_cases hjk : j = k.val
    · subst hjk
      simp_lists
      rw [le_get _ _ (by scalar_tac)]
      simp only [UScalar.cast_bv_eq, i5_post, i4_post1, i1_post, i3_post, i2_post, i_post]
      simp_lists
      exact setWidth_shift _ _
    · have := hinv j (by scalar_tac)
      simp_lists at this ⊢
      exact this
  · simp only [WP.spec_ok]
    intro j hj
    exact hinv j (by scalar_tac)
termination_by 64 - k.val
decreasing_by scalar_decr_tac

@[step] theorem le_bytes.spec (state : Array U64 8#usize) :
    le_bytes state ⦃ r => bytes r = leSpec state ⦄ := by
  unfold le_bytes
  step with le_bytes_loop.spec as ⟨ r, hr ⟩
  apply list_ext_getElem! (n := 64) (by simp [bytes])
    (by rw [leSpec, flatMap_length_const _ 8 (by simp [u64ToLE])]; simp [words])
  intro k hk
  rw [bytes_getElem! _ _ (by simpa using hk), hr k hk]

theorem blake2b_loop.spec (key : Slice U8) (kk : Usize) (kb : Array U8 128#usize) (i : Usize)
    (hkk : kk.val = key.length) (hk : kk.val ≤ 128) (hi : i.val ≤ kk.val)
    (hinv : ∀ k < 128, (kb.val[k]!).bv = if k < i.val then (msgBytes key)[k]! else 0) :
    blake2b_loop key kk kb i ⦃ r => ∀ k < 128, (r.val[k]!).bv = if k < kk.val then (msgBytes key)[k]! else 0 ⦄ := by
  unfold blake2b_loop
  split
  · step*
    intro k hk'
    subst a_post
    by_cases hki : k = i.val
    · subst hki
      simp_lists
      simp [*, show i.val < kk.val by scalar_tac, msgBytes]
    · have := hinv k hk'
      simp_lists at this ⊢
      rw [this]
      by_cases hlt : k < i.val
      · simp [hlt, show k < i2.val by scalar_tac]
      · simp [hlt, show ¬ k < i2.val by scalar_tac]
  · simp only [WP.spec_ok]
    intro k hk'
    rw [hinv k hk', show i.val = kk.val by scalar_tac]
termination_by kk.val - i.val
decreasing_by scalar_decr_tac

theorem hash_eq (key salt personal : List Spec.Byte) (nn : Nat) (msg : List Spec.Byte) :
    Spec.Blake2b.hash key salt personal nn msg =
      ((absorbSpec (Spec.Blake2b.init key.length nn salt personal)
        ((if key.length = 0 then [] else key ++ List.replicate (128 - key.length) 0) ++ msg)).flatMap
        u64ToLE).take nn := rfl

theorem blake2b_spec (key : Slice U8) (salt personal : Array U8 16#usize) (nn : Usize) (msg : Slice U8)
    (hk : key.length ≤ 128) (hnn : nn.val ≤ 64) (hmsg : msg.length + 256 ≤ Usize.max)
    (h64 : msg.length + 256 < 2 ^ 64) :
    blake2b key salt personal nn msg ⦃ r =>
      r.val.map (·.bv) = Spec.Blake2b.hash (msgBytes key) (bytes salt) (bytes personal) nn.val (msgBytes msg) ⦄ := by
  unfold blake2b
  step with blake2b_loop.spec key key.len (Array.repeat 128#usize 0#u8) 0#usize (by simp [Slice.length])
    (by simp [Slice.length] at hk ⊢; omega) (by simp) (by intro k hk'; simp only [md.zeros_get]; simp)
    as ⟨ kb, hkb ⟩
  let* ⟨ s, s_post ⟩ ← Array.to_slice.step_spec
  have hkbytes : bytes kb = msgBytes key ++ List.replicate (128 - key.length) 0 := by
    apply list_ext_getElem! (n := 128) (by simp [bytes]) (by simp [msgBytes, Slice.length] at hk ⊢; omega)
    intro k hk'
    rw [bytes_getElem! _ _ (by simpa using hk'), hkb k hk', getElem!_append']
    have hl : (msgBytes key).length = key.len.val := by simp [msgBytes, Slice.length]
    rw [hl]
    split
    · rfl
    · rename_i hlt
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
      rw [if_pos (by simp [Slice.length] at hk hlt ⊢; omega)]
      rfl
  by_cases hk0 : key.len > 0#usize
  · simp only [hk0, ↓reduceIte]
    let* ⟨ v, v_post ⟩ ← bytes.append_prefix.spec
    let* ⟨ data, data_post ⟩ ← bytes.append.spec
    let* ⟨ a, a_post ⟩ ← init.spec
    have e1 : msgBytes (alloc.vec.Vec.deref data) = (bytes kb).take 128 ++ msgBytes msg := by
      simp [msgBytes, bytes, alloc.vec.Vec.deref, data_post, v_post, s_post, Array.to_slice, List.map_take]
    have hD : msgBytes (alloc.vec.Vec.deref data) =
        (if (msgBytes key).length = 0 then [] else msgBytes key ++ List.replicate (128 - (msgBytes key).length) 0)
          ++ msgBytes msg := by
      have hml : (msgBytes key).length = key.length := by simp [msgBytes, Slice.length]
      rw [e1, hkbytes, hml]
      have hl : key.length ≠ 0 := by simp only [Slice.length]; scalar_tac
      simp only [hl, ↓reduceIte]
      rw [List.take_of_length_le (by simp [msgBytes, Slice.length] at hk ⊢; omega)]
    have hdl : (alloc.vec.Vec.deref data).length ≤ msg.length + 128 := by
      have := congrArg List.length e1
      simp [msgBytes, Slice.length] at this ⊢
      omega
    let* ⟨ h, h_post ⟩ ← absorb.spec
    let* ⟨ a1, a1_post ⟩ ← le_bytes.spec
    let* ⟨ s2, s2_post ⟩ ← Array.to_slice.step_spec
    let* ⟨ r, r_post ⟩ ← bytes.append_prefix.spec
    rw [hash_eq, r_post, s2_post]
    have ha1 : (Array.to_slice a1).val.map (·.bv) = bytes a1 := by simp [Array.to_slice, bytes]
    have hnew : (alloc.vec.Vec.new U8).val = [] := by simp [alloc.vec.Vec.new]
    rw [hnew, List.nil_append, List.map_take, ha1, a1_post, leSpec, h_post, a_post, hD]
    simp [Slice.length]
  · simp only [hk0, ↓reduceIte]
    let* ⟨ v, v_post ⟩ ← bytes.append_prefix.spec
    let* ⟨ data, data_post ⟩ ← bytes.append.spec
    let* ⟨ a, a_post ⟩ ← init.spec
    have e1 : msgBytes (alloc.vec.Vec.deref data) = (bytes kb).take 0 ++ msgBytes msg := by
      simp [msgBytes, bytes, alloc.vec.Vec.deref, data_post, v_post, s_post, Array.to_slice, List.map_take]
    have hD : msgBytes (alloc.vec.Vec.deref data) =
        (if (msgBytes key).length = 0 then [] else msgBytes key ++ List.replicate (128 - (msgBytes key).length) 0)
          ++ msgBytes msg := by
      have hml : (msgBytes key).length = key.length := by simp [msgBytes, Slice.length]
      rw [e1, hkbytes, hml]
      have hl : key.length = 0 := by simp only [Slice.length]; scalar_tac
      simp only [hl, ↓reduceIte, List.take_zero]
    have hdl : (alloc.vec.Vec.deref data).length ≤ msg.length + 128 := by
      have := congrArg List.length e1
      simp [msgBytes, Slice.length] at this ⊢
      omega
    let* ⟨ h, h_post ⟩ ← absorb.spec
    let* ⟨ a1, a1_post ⟩ ← le_bytes.spec
    let* ⟨ s2, s2_post ⟩ ← Array.to_slice.step_spec
    let* ⟨ r, r_post ⟩ ← bytes.append_prefix.spec
    rw [hash_eq, r_post, s2_post]
    have ha1 : (Array.to_slice a1).val.map (·.bv) = bytes a1 := by simp [Array.to_slice, bytes]
    have hnew : (alloc.vec.Vec.new U8).val = [] := by simp [alloc.vec.Vec.new]
    rw [hnew, List.nil_append, List.map_take, ha1, a1_post, leSpec, h_post, a_post, hD]
    simp [Slice.length]

end verissl.blake2b
