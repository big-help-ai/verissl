import Verissl.Proofs.Md5
import Verissl.Proofs.Bytes
import Verissl.Spec.Blake2s
open Aeneas Aeneas.Std Result

/-!
# BLAKE2s

Proofs that the Aeneas translation of `src/blake2s.rs` computes `Spec.Blake2s.hash` for every key
of at most 32 bytes, salt, personalization, output length from 1 to 32 and message, ending in
`blake2s_spec`. G follows ChaCha20's quarter round; message words are read with ChaCha20's
`le_word`, full blocks with `md.load_block`, and the output is cut with `bytes.append_prefix`.
-/

namespace verissl.blake2s
open Spec Spec.Blake2s
open verissl.sha256 (words bytes msgBytes list_ext_getElem! words_getElem! wadd_bv rotr_bv
  bytes_getElem! getElem!_append' flatMap4_getElem! flatMap4_length byte_of_shr)
open verissl.chacha20 (words_get wordToLE_length)

@[step] theorem mix.spec (a b c d x y : U32) :
    mix a b c d x y ⦃ r =>
      (r.1.bv, r.2.1.bv, r.2.2.1.bv, r.2.2.2.bv) = Spec.Blake2s.mix a.bv b.bv c.bv d.bv x.bv y.bv ⦄ := by
  unfold mix Spec.Blake2s.mix ROTR
  step*
  subst_vars
  simp [rotr_bv, *]

@[step] theorem g.spec (v : Array U32 16#usize) (a b c d : Usize) (x y : U32)
    (ha : a.val < 16) (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) :
    g v a b c d x y ⦃ r => words r = G (words v) a.val b.val c.val d.val x.bv y.bv ⦄ := by
  unfold g
  step*
  subst_vars
  simp only [G, words_get v _ ha, words_get v _ hb, words_get v _ hc, words_get v _ hd]
  rw [← va_post]
  simp [words, List.map_set]

/-- The message words in σ[i mod 10] order. -/
def permuted (m : List Word) (i : Nat) : List Word :=
  (List.range 16).map fun k => m[(Spec.Blake2s.SIGMA[i % 10]!)[k]!]!

/-- The column half and the diagonal half of a round, with the permuted words `p`. -/
def cols (v p : List Word) : List Word :=
  let v := G v 0 4 8 12 p[0]! p[1]!
  let v := G v 1 5 9 13 p[2]! p[3]!
  let v := G v 2 6 10 14 p[4]! p[5]!
  G v 3 7 11 15 p[6]! p[7]!

def diags (v p : List Word) : List Word :=
  let v := G v 0 5 10 15 p[8]! p[9]!
  let v := G v 1 6 11 12 p[10]! p[11]!
  let v := G v 2 7 8 13 p[12]! p[13]!
  G v 3 4 9 14 p[14]! p[15]!

theorem round_eq (v m : List Word) (i : Nat) : round v m i = diags (cols v (permuted m i)) (permuted m i) := by
  simp [round, cols, diags, permuted]

@[step] theorem columns.spec (v p : Array U32 16#usize) :
    columns v p ⦃ r => words r = cols (words v) (words p) ⦄ := by
  unfold columns
  step*
  simp only [cols, *]
  simp [words]

@[step] theorem diagonals.spec (v p : Array U32 16#usize) :
    diagonals v p ⦃ r => words r = diags (words v) (words p) ⦄ := by
  unfold diagonals
  step*
  simp only [diags, *]
  simp [words]

/-! ### The message permutation -/

set_option maxRecDepth 20000 in
theorem SIGMA_vals : SIGMA.val.map (·.val) = Spec.Blake2s.SIGMA.flatten := by unfold SIGMA; rfl

theorem sigma_facts : ∀ i : Fin 10, ∀ k : Fin 16,
    Spec.Blake2s.SIGMA.flatten[16 * i.val + k.val]! = (Spec.Blake2s.SIGMA[i.val]!)[k.val]! ∧
      (Spec.Blake2s.SIGMA[i.val]!)[k.val]! < 16 := by
  decide +kernel

theorem permute_loop.spec (m : Array U32 16#usize) (s : Usize) (p : Array U32 16#usize) (k : Usize)
    (i : Nat) (hi : i < 10) (hs : s.val = 16 * i) (hk : k.val ≤ 16)
    (hinv : ∀ j < k.val, (p.val[j]!).bv = (words m)[(Spec.Blake2s.SIGMA[i]!)[j]!]!) :
    permute_loop m s p k ⦃ r => ∀ j < 16, (r.val[j]!).bv = (words m)[(Spec.Blake2s.SIGMA[i]!)[j]!]! ⦄ := by
  unfold permute_loop
  split
  · obtain ⟨h1, h2⟩ := sigma_facts ⟨i, hi⟩ ⟨k.val, by scalar_tac⟩
    simp only at h1 h2
    let* ⟨ i0, i0_post ⟩ ← Usize.add_spec
    let* ⟨ i1, i1_post ⟩ ← Array.index_usize_spec
    have hi1 : i1.val = (Spec.Blake2s.SIGMA[i]!)[k.val]! := by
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

@[step] theorem permute.spec (m : Array U32 16#usize) (r : Usize) :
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

theorem message_loop.spec (block : Array U8 64#usize) (m : Array U32 16#usize) (i : Usize)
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
      rw [i1_post, s_post, chacha20.to_slice_msgBytes]
      simp [words16, show i.val < 16 by scalar_tac]
    · have := hinv j (by scalar_tac)
      simp_lists at this ⊢
      exact this
  · simp only [WP.spec_ok]
    intro j hj
    exact hinv j (by scalar_tac)
termination_by 16 - i.val
decreasing_by scalar_decr_tac

@[step] theorem message.spec (block : Array U8 64#usize) :
    message block ⦃ m => words m = words16 (bytes block) ⦄ := by
  unfold message
  step with message_loop.spec as ⟨ m, hm ⟩
  apply list_ext_getElem! (n := 16) (by simp [words]) (by simp [words16])
  intro j hj
  rw [words_getElem! _ _ (by scalar_tac), hm j hj]

/-- The work vector at the start of F. -/
def startV (h : List Word) (t : Nat) (f : Bool) : List Word :=
  let v := h ++ IV
  let v := v.set 12 (v[12]! ^^^ BitVec.ofNat 32 t)
  let v := v.set 13 (v[13]! ^^^ BitVec.ofNat 32 (t / 2 ^ 32))
  if f then v.set 14 (v[14]! ^^^ 0xffffffff) else v

theorem cast32_bv (t : U64) : (UScalar.cast UScalarTy.U32 t).bv = BitVec.ofNat 32 t.val := by
  apply BitVec.eq_of_toNat_eq
  simp [UScalar.cast_val_eq]

@[step] theorem start.spec (h : Array U32 8#usize) (t : U64) (last : Bool) :
    start h t last ⦃ v => words v = startV (words h) t.val last ⦄ := by
  obtain ⟨a, b, c, d, e, f, g, k, hs⟩ := verissl.sha256.List.eight h.val (by simp)
  have hw : words h = [a.bv, b.bv, c.bv, d.bv, e.bv, f.bv, g.bv, k.bv] := by simp [words, hs]
  rw [hw]
  unfold start
  cases last
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    step*
    simp only [hs, List.getElem_cons_succ, List.getElem_cons_zero] at *
    simp only [startV, IV, words, Array.make_val, List.map_cons, List.map_nil, *, cast32_bv,
      UScalar.bv_xor, sha256.H0]
    simp [Nat.shiftRight_eq_div_pow]

/-- Rounds `r … 9` on the work vector. -/
def rounds (m : List Word) (r : Nat) (v : List Word) : List Word :=
  (List.range' r (10 - r)).foldl (fun v i => round v m i) v

theorem rounds_succ (m : List Word) (r : Nat) (hr : r < 10) (v : List Word) :
    rounds m r v = rounds m (r + 1) (round v m r) := by
  unfold rounds
  rw [show 10 - r = (10 - (r + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]

theorem compress_loop0.spec (m v : Array U32 16#usize) (r : Usize) (hr : r.val ≤ 10) :
    compress_loop0 m v r ⦃ res => words res = rounds (words m) r.val (words v) ⦄ := by
  unfold compress_loop0
  split
  · step*
    rw [res_post, v1_post, a_post, p_post, ← round_eq, rounds_succ _ r.val (by scalar_tac) (words v), r1_post]
  · step*
    rw [show r.val = 10 by scalar_tac]
    rfl
termination_by 10 - r.val
decreasing_by scalar_decr_tac

theorem compress_loop1.spec (h : Array U32 8#usize) (v : Array U32 16#usize) (out : Array U32 8#usize)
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

@[step] theorem compress.spec (h : Array U32 8#usize) (block : Array U8 64#usize) (t : U64) (last : Bool) :
    compress h block t last ⦃ r => words r = F (words h) (words16 (bytes block)) t.val last ⦄ := by
  unfold compress
  step*
  step with compress_loop0.spec as ⟨ v1, hv1 ⟩
  step with compress_loop1.spec as ⟨ r, hr ⟩
  have hv : (List.range 10).foldl (fun v i => round v (words16 (bytes block)) i)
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

theorem cast32_usize_bv (x : Usize) : (UScalar.cast UScalarTy.U32 x).bv = BitVec.ofNat 32 x.val := by
  apply BitVec.eq_of_toNat_eq
  simp [UScalar.cast_val_eq]

@[step] theorem init.spec (kk nn : Usize) (salt personal : Array U8 8#usize) :
    init kk nn salt personal ⦃ r => words r = Spec.Blake2s.init kk.val nn.val (bytes salt) (bytes personal) ⦄ := by
  unfold init
  step*
  simp only [Spec.Blake2s.init, IV, words, Array.make_val, List.map_cons, List.map_nil, *, UScalar.bv_xor,
    cast32_usize_bv, chacha20.to_slice_msgBytes, sha256.H0]
  simp
  rw [show (1795745383#32 : BitVec 32) = 1779033703#32 ^^^ 16842752#32 by decide]
  simp only [BitVec.xor_assoc]

theorem last_block_loop.spec (data : Slice U8) (off : Usize) (b : Array U8 64#usize) (i : Usize)
    (hoff : off.val ≤ data.length) (hrem : data.length - off.val ≤ 64) (hi : i.val ≤ data.length - off.val)
    (hinv : ∀ k < 64, (b.val[k]!).bv = if k < i.val then (msgBytes data)[off.val + k]! else 0) :
    last_block_loop data off b i ⦃ r =>
      ∀ k < 64, (r.val[k]!).bv = if k < data.length - off.val then (msgBytes data)[off.val + k]! else 0 ⦄ := by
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
    (hrem : data.length - off.val ≤ 64) :
    last_block data off ⦃ r =>
      bytes r = (msgBytes data).drop off.val ++ List.replicate (64 - (data.length - off.val)) 0 ⦄ := by
  unfold last_block
  step with last_block_loop.spec as ⟨ r, hr ⟩
  · intro k hk; simp only [md.zeros_get]; simp
  have hlen : ((msgBytes data).drop off.val).length = data.length - off.val := by
    simp [msgBytes, Slice.length]
  have hl : ((msgBytes data).drop off.val ++ List.replicate (64 - (data.length - off.val)) 0).length = 64 := by
    simp only [List.length_append, hlen, List.length_replicate]; omega
  apply list_ext_getElem! (n := 64) (by simp [bytes]) hl
  intro k hk
  rw [bytes_getElem! _ _ (by simpa using hk), hr k hk, getElem!_append', hlen]
  by_cases hlt : k < data.length - off.val
  · simp only [hlt, ite_true]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  · simp only [hlt, ite_false]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_replicate,
      show k - (data.length - off.val) < 64 - (data.length - off.val) by omega]

/-! ### The data blocks -/

/-- The number of blocks of `n` bytes of data (at least one). -/
def ddOf (n : Nat) : Nat := if n = 0 then 1 else (n + 63) / 64

/-- The data padded with zeros to `ddOf` whole blocks. -/
def padD (D : List Spec.Byte) : List Spec.Byte := D ++ List.replicate (64 * ddOf D.length - D.length) 0

/-- The compression of every block but the last, as the spec folds it. -/
def step64 (D : List Spec.Byte) (h : List Word) (i : Nat) : List Word :=
  F h (words16 (blocks 64 (padD D))[i]!) (64 * (i + 1)) false

/-- Everything `hash` does to the data after the parameter block. -/
def absorbSpec (H : List Word) (D : List Spec.Byte) : List Word :=
  F ((List.range (ddOf D.length - 1)).foldl (step64 D) H)
    (words16 (blocks 64 (padD D))[ddOf D.length - 1]!) D.length true

theorem padD_length (D : List Spec.Byte) : (padD D).length = 64 * ddOf D.length := by
  simp only [padD, ddOf, List.length_append, List.length_replicate]
  split <;> omega

theorem blocks_padD (D : List Spec.Byte) (i : Nat) (hi : i < ddOf D.length) :
    (blocks 64 (padD D))[i]! = ((padD D).drop (64 * i)).take 64 := by
  simp only [blocks, padD_length]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem block_full (D : List Spec.Byte) (i : Nat) (hi : i + 1 < ddOf D.length) :
    (blocks 64 (padD D))[i]! = (D.drop (64 * i)).take 64 := by
  have h64 : 64 * i + 64 ≤ D.length := by simp only [ddOf] at hi; split at hi <;> omega
  rw [blocks_padD _ _ (by omega), padD, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

theorem block_last (D : List Spec.Byte) :
    (blocks 64 (padD D))[ddOf D.length - 1]! =
      D.drop (64 * (ddOf D.length - 1)) ++ List.replicate (64 - (D.length - 64 * (ddOf D.length - 1))) 0 := by
  have hd : 0 < ddOf D.length := by simp only [ddOf]; split <;> omega
  have hle : 64 * (ddOf D.length - 1) ≤ D.length := by simp only [ddOf]; split <;> omega
  have hgt : D.length ≤ 64 * ddOf D.length := by simp only [ddOf]; split <;> omega
  rw [blocks_padD _ _ (by omega), padD, List.drop_append_of_le_length hle, List.take_append,
    List.take_of_length_le (show (D.drop _).length ≤ 64 by simp; omega), List.take_replicate]
  congr 2
  simp
  omega

theorem cast64_usize_val (x : Usize) (hx : x.val < 2 ^ 64) : (UScalar.cast UScalarTy.U64 x).val = x.val := by
  simp [UScalar.cast_val_eq]; omega

theorem absorb_loop.spec (H : List Word) (data : Slice U8) (dd : Usize) (s : Array U32 8#usize) (i : Usize)
    (hdd : dd.val = ddOf data.length) (hi : i.val + 1 ≤ dd.val) (hlen : data.length + 63 ≤ Usize.max)
    (h64 : data.length + 64 < 2 ^ 64)
    (hs : words s = (List.range i.val).foldl (step64 (msgBytes data)) H) :
    absorb_loop data dd s i ⦃ r =>
      words r = (List.range (dd.val - 1)).foldl (step64 (msgBytes data)) H ⦄ := by
  unfold absorb_loop
  let* ⟨ i1, i1_post ⟩ ← Usize.add_spec
  spec_split
  · have hb : 64 * i.val + 64 ≤ data.length := by
      have : i1.val < dd.val := by scalar_tac
      simp only [ddOf] at hdd; split at hdd <;> omega
    let* ⟨ i2, i2_post ⟩ ← Usize.mul_spec
    let* ⟨ a, a_post ⟩ ← md.load_block.spec
    let* ⟨ i3, i3_post ⟩ ← Usize.mul_spec
    let* ⟨ i4, i4_post ⟩ ← UScalar.cast.step_spec
    let* ⟨ s1, s1_post ⟩ ← compress.spec
    have hs1 : words s1 = (List.range i1.val).foldl (step64 (msgBytes data)) H := by
      rw [s1_post, i1_post, List.range_succ, List.foldl_append, ← hs, a_post, i4_post,
        cast64_usize_val _ (by scalar_tac), i3_post, i1_post, i2_post]
      simp only [List.foldl_cons, List.foldl_nil, step64]
      rw [block_full _ _ (by simp [msgBytes, Slice.length] at hdd ⊢; scalar_tac)]
    step with absorb_loop.spec H data dd s1 i1 hdd (by scalar_tac) hlen h64 hs1 as ⟨ r, hr ⟩
    exact hr
  · simp only [step_simps]
    rw [hs, show dd.val - 1 = i.val by scalar_tac]
termination_by dd.val - i.val
decreasing_by scalar_decr_tac

@[step] theorem absorb.spec (h : Array U32 8#usize) (data : Slice U8)
    (hlen : data.length + 63 ≤ Usize.max) (h64 : data.length + 64 < 2 ^ 64) :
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
    have hb : 64 * i1.val ≤ data.length ∧ data.length - 64 * i1.val ≤ 64 := by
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
    have hb : 64 * i1.val ≤ data.length ∧ data.length - 64 * i1.val ≤ 64 := by
      rw [i1_post]; simp only [ddOf] at hdd; split at hdd <;> scalar_tac
    step with last_block.spec data i2 (by scalar_tac) (by scalar_tac) as ⟨ a, a_post ⟩
    let* ⟨ i4, i4_post ⟩ ← UScalar.cast.step_spec
    step with compress.spec as ⟨ r, r_post ⟩
    rw [r_post, hs, a_post, i4_post, cast64_usize_val _ (by scalar_tac), absorbSpec, block_last, hn,
      i2_post, i1_post, ← hdd]
    simp [hlen']

/-! ### Output and the whole function -/

abbrev leSpec (state : Array U32 8#usize) : List Spec.Byte := (words state).flatMap wordToLE

theorem le_byte (state : Array U32 8#usize) (i b : Nat) (hi : i < 8) (hb : b < 4) :
    (leSpec state)[4 * i + b]! = (wordToLE (state.val[i]!).bv)[b]! := by
  rw [leSpec, flatMap4_getElem! wordToLE wordToLE_length _ _ _ (by simp [words]; omega) hb,
    words_getElem! _ _ (by scalar_tac)]

theorem le_bytes_loop.spec (state : Array U32 8#usize) (out : Array U8 32#usize) (i : Usize)
    (hi : i.val ≤ 8) (hinv : ∀ k < 4 * i.val, (out.val[k]!).bv = (leSpec state)[k]!) :
    le_bytes_loop state out i ⦃ r => ∀ k < 32, (r.val[k]!).bv = (leSpec state)[k]! ⦄ := by
  unfold le_bytes_loop
  split
  · step*
    intro k hk
    by_cases hlt : k < 4 * i.val
    · have := hinv k hlt
      simp_lists [*] at this ⊢
      exact this
    · obtain ⟨b, rfl, hb⟩ : ∃ b, k = 4 * i.val + b ∧ b < 4 := ⟨k - 4 * i.val, by omega, by scalar_tac⟩
      rw [le_byte _ _ _ (by scalar_tac) hb]
      subst_vars
      rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl | rfl
      all_goals
        simp_lists [*]
        simp only [wordToLE, UScalar.cast_bv_eq, *]
        simp
        simp [(byte_of_shr _).1, (byte_of_shr _).2.1, (byte_of_shr _).2.2.1, (byte_of_shr _).2.2.2]
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 8 - i.val
decreasing_by scalar_decr_tac

@[step] theorem le_bytes.spec (state : Array U32 8#usize) :
    le_bytes state ⦃ r => bytes r = leSpec state ⦄ := by
  unfold le_bytes
  step with le_bytes_loop.spec as ⟨ r, hr ⟩
  apply list_ext_getElem! (n := 32) (by simp [bytes])
    (by simp only [leSpec, flatMap4_length wordToLE wordToLE_length, words, List.length_map]; simp)
  intro k hk
  rw [← hr k hk]
  simp [bytes, List.getElem?_eq_getElem (show k < r.val.length by simp; omega)]

theorem blake2s_loop.spec (key : Slice U8) (kk : Usize) (kb : Array U8 64#usize) (i : Usize)
    (hkk : kk.val = key.length) (hk : kk.val ≤ 64) (hi : i.val ≤ kk.val)
    (hinv : ∀ k < 64, (kb.val[k]!).bv = if k < i.val then (msgBytes key)[k]! else 0) :
    blake2s_loop key kk kb i ⦃ r => ∀ k < 64, (r.val[k]!).bv = if k < kk.val then (msgBytes key)[k]! else 0 ⦄ := by
  unfold blake2s_loop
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
    Spec.Blake2s.hash key salt personal nn msg =
      ((absorbSpec (Spec.Blake2s.init key.length nn salt personal)
        ((if key.length = 0 then [] else key ++ List.replicate (64 - key.length) 0) ++ msg)).flatMap
        wordToLE).take nn := rfl

theorem blake2s_spec (key : Slice U8) (salt personal : Array U8 8#usize) (nn : Usize) (msg : Slice U8)
    (hk : key.length ≤ 64) (hnn : nn.val ≤ 32) (hmsg : msg.length + 128 ≤ Usize.max)
    (h64 : msg.length + 128 < 2 ^ 64) :
    blake2s key salt personal nn msg ⦃ r =>
      r.val.map (·.bv) = Spec.Blake2s.hash (msgBytes key) (bytes salt) (bytes personal) nn.val (msgBytes msg) ⦄ := by
  unfold blake2s
  step with blake2s_loop.spec key key.len (Array.repeat 64#usize 0#u8) 0#usize (by simp [Slice.length])
    (by simp [Slice.length] at hk ⊢; omega) (by simp) (by intro k hk'; simp only [md.zeros_get]; simp)
    as ⟨ kb, hkb ⟩
  let* ⟨ s, s_post ⟩ ← Array.to_slice.step_spec
  have hkbytes : bytes kb = msgBytes key ++ List.replicate (64 - key.length) 0 := by
    apply list_ext_getElem! (n := 64) (by simp [bytes]) (by simp [msgBytes, Slice.length] at hk ⊢; omega)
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
    have e1 : msgBytes (alloc.vec.Vec.deref data) = (bytes kb).take 64 ++ msgBytes msg := by
      simp [msgBytes, bytes, alloc.vec.Vec.deref, data_post, v_post, s_post, Array.to_slice, List.map_take]
    have hD : msgBytes (alloc.vec.Vec.deref data) =
        (if (msgBytes key).length = 0 then [] else msgBytes key ++ List.replicate (64 - (msgBytes key).length) 0)
          ++ msgBytes msg := by
      have hml : (msgBytes key).length = key.length := by simp [msgBytes, Slice.length]
      rw [e1, hkbytes, hml]
      have hl : key.length ≠ 0 := by simp only [Slice.length]; scalar_tac
      simp only [hl, ↓reduceIte]
      rw [List.take_of_length_le (by simp [msgBytes, Slice.length] at hk ⊢; omega)]
    have hdl : (alloc.vec.Vec.deref data).length ≤ msg.length + 64 := by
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
        (if (msgBytes key).length = 0 then [] else msgBytes key ++ List.replicate (64 - (msgBytes key).length) 0)
          ++ msgBytes msg := by
      have hml : (msgBytes key).length = key.length := by simp [msgBytes, Slice.length]
      rw [e1, hkbytes, hml]
      have hl : key.length = 0 := by simp only [Slice.length]; scalar_tac
      simp only [hl, ↓reduceIte, List.take_zero]
    have hdl : (alloc.vec.Vec.deref data).length ≤ msg.length + 64 := by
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

end verissl.blake2s
