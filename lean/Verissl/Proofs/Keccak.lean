import Verissl.Proofs.Siphash
import Verissl.Proofs.Md5
import Verissl.Proofs.Bytes
import Verissl.Spec.Keccak
open Aeneas Aeneas.Std Result

/-!
# Keccak

Proofs that the Aeneas translation of `src/keccak.rs` computes `Spec.Keccak.sponge` for every rate
(a multiple of 8 up to 200 bytes), domain byte, message and output length, ending in
`keccak_spec`. The step mappings are loops over the 25 lanes, each proven equal to its spec
lane by lane; message lanes are read with Poly1305's proven `load_le`, and the message is split
into blocks with the lemmas of `Proofs/Md.lean`.
-/

namespace verissl.keccak
open Spec Spec.Keccak
open verissl.sha256 (bytes msgBytes msgBytes_length list_ext_getElem! bytes_getElem! getElem!_append')
open verissl.poly1305 (leBytesToNum_lt)
open verissl.siphash (leBytesToNum_zeros cast64_bv)

/-- The lanes as the spec sees them. -/
abbrev ls {n : Usize} (s : Array U64 n) : List Lane := s.val.map (·.bv)

theorem ls_getElem! {n : Usize} (s : Array U64 n) (j : Nat) (hj : j < n.val) : (ls s)[j]! = (s.val[j]!).bv := by
  have : j < s.val.length := by simp [hj]
  simp [ls, List.getElem?_eq_getElem this]

theorem rotl_bv (x : U64) (n : U32) : (core.num.U64.rotate_left x n).bv = x.bv.rotateLeft n.val := rfl

/-- The pattern of every lane loop: writing lane `j` keeps the invariant for the lanes before it. -/
theorem set_inv {n : Usize} (out : Array U64 n) (j : Usize) (v : U64) (f : Nat → Lane) (m : Nat)
    (hj : j.val < n.val) (hm : m = j.val + 1)
    (hinv : ∀ k < j.val, (out.val[k]!).bv = f k) (hv : v.bv = f j.val) :
    ∀ k < m, ((out.set j v).val[k]!).bv = f k := by
  intro k hk
  by_cases hkj : k = j.val
  · subst hkj; simp_lists; exact hv
  · have := hinv k (by omega)
    simp_lists at this ⊢
    exact this

theorem map_range_get {α} [Inhabited α] (f : Nat → α) (n j : Nat) (hj : j < n) :
    ((List.range n).map f)[j]! = f j := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

/-- Reading lane `j` of an array, as the spec does. -/
theorem lane {n : Usize} (s : Array U64 n) (j : Nat) (hj : j < n.val) :
    (ls s)[j]! = (s.val[j]'(by simp; omega)).bv := by
  simp [ls, List.getElem?_eq_getElem (show j < s.val.length by simp; omega)]

/-! ### θ -/

def Cs (A : List Lane) : List Lane :=
  (List.range 5).map fun x => A[x]! ^^^ A[x + 5]! ^^^ A[x + 10]! ^^^ A[x + 15]! ^^^ A[x + 20]!

theorem theta_loop0.spec (a : Array U64 25#usize) (c : Array U64 5#usize) (x : Usize) (hx : x.val ≤ 5)
    (hinv : ∀ k < x.val, (c.val[k]!).bv = (Cs (ls a))[k]!) :
    theta_loop0 a c x ⦃ r => ∀ k < 5, (r.val[k]!).bv = (Cs (ls a))[k]! ⦄ := by
  unfold theta_loop0
  split
  · step*
    rw [a1_post]
    refine set_inv _ _ _ _ _ (by scalar_tac) (by scalar_tac) hinv ?_
    have hx5 : x.val < 5 := by scalar_tac
    simp only [Cs, *]
    simp_lists
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx5]
    simp [ls, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show x.val + 20 < a.val.length by simp; omega),
      List.getElem?_eq_getElem (show x.val + 15 < a.val.length by simp; omega),
      List.getElem?_eq_getElem (show x.val + 10 < a.val.length by simp; omega),
      List.getElem?_eq_getElem (show x.val + 5 < a.val.length by simp; omega),
      List.getElem?_eq_getElem (show x.val < a.val.length by simp; omega)]
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 5 - x.val
decreasing_by scalar_decr_tac

theorem theta_loop1.spec (a : Array U64 25#usize) (c : Array U64 5#usize) (out : Array U64 25#usize) (j : Usize)
    (hc : ∀ k < 5, (c.val[k]!).bv = (Cs (ls a))[k]!) (hj : j.val ≤ 25)
    (hinv : ∀ k < j.val, (out.val[k]!).bv = (Spec.Keccak.theta (ls a))[k]!) :
    theta_loop1 a c out j ⦃ r => ∀ k < 25, (r.val[k]!).bv = (Spec.Keccak.theta (ls a))[k]! ⦄ := by
  unfold theta_loop1
  split
  · step*
    rw [a1_post]
    refine set_inv _ _ _ _ _ (by scalar_tac) (by scalar_tac) hinv ?_
    have hj25 : j.val < 25 := by scalar_tac
    have e2 : i2.val = (j.val % 5 + 4) % 5 := by scalar_tac
    have e6 : i6.val = (j.val % 5 + 1) % 5 := by scalar_tac
    have h3 := hc i2.val (by scalar_tac)
    have h7 := hc i6.val (by scalar_tac)
    simp_lists at h3 h7
    simp only [Spec.Keccak.theta, map_range_get _ _ _ hj25, map_range_get _ _ _ (show j.val % 5 < 5 by omega)]
    rw [← Cs, ← e2, ← e6, ← h3, ← h7, lane a _ hj25]
    simp only [i9_post1, i4_post1, i8_post, rotl_bv, i_post, i3_post, i7_post, BitVec.xor_assoc]
    rfl
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 25 - j.val
decreasing_by scalar_decr_tac

theorem ls_ext {n : Usize} (r : Array U64 n) (L : List Lane) (hL : L.length = n.val)
    (h : ∀ k < n.val, (r.val[k]!).bv = L[k]!) : ls r = L := by
  apply list_ext_getElem! (n := n.val) (by simp) hL
  intro k hk
  rw [ls_getElem! _ _ hk, h k hk]

@[step] theorem theta.spec (a : Array U64 25#usize) : theta a ⦃ r => ls r = Spec.Keccak.theta (ls a) ⦄ := by
  unfold keccak.theta
  step with theta_loop0.spec a _ 0#usize (by simp) (by simp) as ⟨ c, hc ⟩
  step with theta_loop1.spec a c _ 0#usize hc (by simp) (by simp) as ⟨ r, hr ⟩
  exact ls_ext r _ (by simp [Spec.Keccak.theta]) hr

/-! ### ρ and π -/

theorem ROT_vals : ROT.val.map (·.val) = rhoOffsets := by unfold ROT; decide

theorem rho_pi_loop.spec (a out : Array U64 25#usize) (j : Usize) (hj : j.val ≤ 25)
    (hinv : ∀ k < j.val, (out.val[k]!).bv = (pi (rho (ls a)))[k]!) :
    rho_pi_loop a out j ⦃ r => ∀ k < 25, (r.val[k]!).bv = (pi (rho (ls a)))[k]! ⦄ := by
  unfold rho_pi_loop
  split
  · step*
    rw [a1_post]
    refine set_inv _ _ _ _ _ (by scalar_tac) (by scalar_tac) hinv ?_
    have hj25 : j.val < 25 := by scalar_tac
    have hsrc : src.val = (j.val % 5 + 3 * (j.val / 5)) % 5 + 5 * (j.val % 5) := by scalar_tac
    have hs25 : src.val < 25 := by omega
    have hrot : (ROT.val[src.val]!).val = rhoOffsets[src.val]! := by
      rw [← ROT_vals, verissl.md5.map_getElem! _ _ _ (by simp; omega)]
    simp only [pi, rho, map_range_get _ _ _ hj25, ← hsrc, map_range_get _ _ _ hs25, lane a _ hs25, ← hrot]
    simp only [i7_post, rotl_bv, i5_post, i6_post]
    simp_lists
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 25 - j.val
decreasing_by scalar_decr_tac

@[step] theorem rho_pi.spec (a : Array U64 25#usize) : rho_pi a ⦃ r => ls r = pi (rho (ls a)) ⦄ := by
  unfold rho_pi
  step with rho_pi_loop.spec a _ 0#usize (by simp) (by simp) as ⟨ r, hr ⟩
  exact ls_ext r _ (by simp [pi]) hr

/-! ### χ -/

theorem chi_loop.spec (a out : Array U64 25#usize) (j : Usize) (hj : j.val ≤ 25)
    (hinv : ∀ k < j.val, (out.val[k]!).bv = (Spec.Keccak.chi (ls a))[k]!) :
    chi_loop a out j ⦃ r => ∀ k < 25, (r.val[k]!).bv = (Spec.Keccak.chi (ls a))[k]! ⦄ := by
  unfold chi_loop
  split
  · step*
    rw [a1_post]
    refine set_inv _ _ _ _ _ (by scalar_tac) (by scalar_tac) hinv ?_
    have hj25 : j.val < 25 := by scalar_tac
    have e3 : i3.val = (j.val % 5 + 1) % 5 + 5 * (j.val / 5) := by scalar_tac
    have e8 : i8.val = (j.val % 5 + 2) % 5 + 5 * (j.val / 5) := by scalar_tac
    simp only [Spec.Keccak.chi, map_range_get _ _ _ hj25, ← e3, ← e8, lane a _ hj25,
      lane a _ (show i3.val < 25 by omega), lane a _ (show i8.val < 25 by omega)]
    simp only [i11_post1, i10_post1, i5_post, UScalar.bv_not, i_post, i4_post, i9_post]
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 25 - j.val
decreasing_by scalar_decr_tac

@[step] theorem chi.spec (a : Array U64 25#usize) : chi a ⦃ r => ls r = Spec.Keccak.chi (ls a) ⦄ := by
  unfold keccak.chi
  step with chi_loop.spec a _ 0#usize (by simp) (by simp) as ⟨ r, hr ⟩
  exact ls_ext r _ (by simp [Spec.Keccak.chi]) hr

/-! ### The permutation -/

theorem RC_lanes : ls RC = (List.range 24).map Spec.Keccak.RC := by
  unfold RC; decide +kernel

/-- Rounds `i … 23`. -/
def rounds (i : Nat) (A : List Lane) : List Lane := (List.range' i (24 - i)).foldl rnd A

theorem rounds_succ (i : Nat) (hi : i < 24) (A : List Lane) : rounds i A = rounds (i + 1) (rnd A i) := by
  unfold rounds
  rw [show 24 - i = (24 - (i + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]

theorem permute_loop.spec (s : Array U64 25#usize) (i : Usize) (hi : i.val ≤ 24) :
    permute_loop s i ⦃ r => ls r = rounds i.val (ls s) ⦄ := by
  unfold permute_loop
  split
  · step*
    have hi24 : i.val < 24 := by scalar_tac
    have hrc : i1.bv = Spec.Keccak.RC i.val := by
      have := congrArg (·[i.val]!) RC_lanes
      simp only [map_range_get _ _ _ hi24, lane RC _ hi24] at this
      rw [i1_post, ← this]
    rw [r_post, rounds_succ _ hi24, ← i4_post]
    congr 1
    rw [t1_post, rnd, iota, ← a_post, ← a1_post, ← t_post]
    have hset : (t.set 0#usize i3).val = t.val.set 0 i3 := by simp
    simp only [ls, hset, List.map_set]
    congr 1
    simp only [i3_post1, hrc, i2_post]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < t.val.length by simp)]
  · step*
    rw [show i.val = 24 by scalar_tac]
    rfl
termination_by 24 - i.val
decreasing_by scalar_decr_tac

@[step] theorem permute.spec (a : Array U64 25#usize) : permute a ⦃ r => ls r = keccakF (ls a) ⦄ := by
  unfold permute
  step with permute_loop.spec as ⟨ r, hr ⟩
  rw [hr, rounds, keccakF, List.range_eq_range']

/-! ### XOR-ing a block into the state -/

theorem zipWith_get (A B : List Lane) (k : Nat) (hA : k < A.length) (hB : k < B.length) :
    (List.zipWith (· ^^^ ·) A B)[k]! = A[k]! ^^^ B[k]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hA,
    List.getElem?_eq_getElem hB]

/-- The lanes of a block of `rate` bytes padded with zeros to 200 (Pᵢ ‖ 0ᶜ). -/
abbrev blockLanes (rate : Nat) (B : List Spec.Byte) : List Lane := lanes (B ++ List.replicate (200 - rate) 0)

theorem lanes_get (X : List Spec.Byte) (k : Nat) (hk : k < 25) :
    (lanes X)[k]! = BitVec.ofNat 64 (leBytesToNum ((X.drop (8 * k)).take 8)) := by
  simp only [lanes, map_range_get _ _ _ hk]

/-- The block lanes: lane k < rate/8 comes from bytes 8k … 8k+7 of the block, the rest are zero. -/
theorem blockLanes_get (rate : Nat) (B : List Spec.Byte) (hB : B.length = rate) (hr8 : rate % 8 = 0)
    (hr : rate ≤ 200) (k : Nat) (hk : k < 25) :
    (blockLanes rate B)[k]! =
      if k < rate / 8 then BitVec.ofNat 64 (leBytesToNum ((B.drop (8 * k)).take 8)) else 0 := by
  rw [blockLanes, lanes_get _ _ hk]
  split
  · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  · rw [List.drop_append, List.drop_eq_nil_of_le (show B.length ≤ 8 * k by omega), List.nil_append,
      List.drop_replicate, List.take_replicate, leBytesToNum_zeros]
    rfl

theorem xor_block_loop.spec (s : Array U64 25#usize) (b : Slice U8) (off rate : Usize) (out : Array U64 25#usize)
    (i : Usize) (hr8 : rate.val % 8 = 0) (hr : rate.val ≤ 200) (hb : off.val + rate.val ≤ b.length)
    (hi : i.val ≤ rate.val / 8)
    (hinv : ∀ k < 25, (out.val[k]!).bv = if k < i.val then
      (ls s)[k]! ^^^ (blockLanes rate.val (((msgBytes b).drop off.val).take rate.val))[k]! else (ls s)[k]!) :
    xor_block_loop s b off rate out i ⦃ r => ∀ k < 25, (r.val[k]!).bv =
      (ls s)[k]! ^^^ (blockLanes rate.val (((msgBytes b).drop off.val).take rate.val))[k]! ⦄ := by
  unfold xor_block_loop
  have hBl : (((msgBytes b).drop off.val).take rate.val).length = rate.val := by
    simp [msgBytes, Slice.length] at hb ⊢; omega
  step*
  · intro k hk
    subst a_post
    by_cases hki : k = i.val
    · subst hki
      have hl : ((((msgBytes b).drop off.val).take rate.val).drop (8 * i.val)).take 8 =
          ((msgBytes b).drop (off.val + 8 * i.val)).take 8 := by
        rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by scalar_tac)]
      rw [blockLanes_get _ _ hBl hr8 hr _ hk, if_pos (show i.val < rate.val / 8 by scalar_tac), hl,
        if_pos (show i.val < i8.val by scalar_tac), lane s _ hk]
      simp_lists
      simp only [i7_post1, i6_post, cast64_bv, i5_post, i4_post, i3_post, i2_post]
    · have := hinv k hk
      simp_lists at this ⊢
      rw [this]
      by_cases hlt : k < i.val
      · simp [hlt, show k < i8.val by scalar_tac]
      · simp [hlt, show ¬ k < i8.val by scalar_tac]
  · intro k hk
    rw [hinv k hk]
    by_cases hlt : k < i.val
    · simp [hlt]
    · simp only [hlt, ite_false]
      rw [blockLanes_get _ _ hBl hr8 hr _ hk, if_neg (by scalar_tac)]
      simp
termination_by rate.val / 8 - i.val
decreasing_by scalar_decr_tac

@[step] theorem xor_block.spec (s : Array U64 25#usize) (b : Slice U8) (off rate : Usize)
    (hr8 : rate.val % 8 = 0) (hr : rate.val ≤ 200) (hb : off.val + rate.val ≤ b.length) :
    xor_block s b off rate ⦃ r =>
      ls r = List.zipWith (· ^^^ ·) (ls s) (blockLanes rate.val (((msgBytes b).drop off.val).take rate.val)) ⦄ := by
  unfold xor_block
  step with xor_block_loop.spec s b off rate s 0#usize hr8 hr hb (by simp)
    (by intro k hk; rw [ls_getElem! s _ hk]; simp) as ⟨ r, hr' ⟩
  apply ls_ext r _ (by simp [lanes]) _
  intro k hk
  rw [hr' k hk, zipWith_get _ _ _ (by simpa [ls] using hk) (by simpa [lanes] using hk)]

/-! ### The last block -/

/-- The padding bytes after the message in its last block, `q` of them (FIPS 202 appendix B.2). -/
def padTail (q : Nat) (ds : Spec.Byte) : List Spec.Byte :=
  let T := ds :: List.replicate (q - 1) 0
  T.set (q - 1) (T[q - 1]! ^^^ 0x80)

theorem padTail_length (q : Nat) (ds : Spec.Byte) (hq : 0 < q) : (padTail q ds).length = q := by
  simp [padTail]; omega

theorem padTail_get (q : Nat) (ds : Spec.Byte) (m : Nat) (hm : m < q) :
    (padTail q ds)[m]! = (if m = 0 then ds else 0) ^^^ (if m = q - 1 then 0x80 else 0) := by
  have hT : ∀ j < q, (ds :: List.replicate (q - 1) (0 : Spec.Byte))[j]! = if j = 0 then ds else 0 := by
    intro j hj
    rcases j with _ | j
    · rfl
    · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_replicate,
        show j < q - 1 by omega, ite_true, Option.getD_some]
      rfl
  simp only [padTail]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases h1 : q - 1 = m
  · rw [if_pos h1, if_pos (by simp only [List.length_cons, List.length_replicate]; omega), Option.getD_some,
      hT _ (by omega), h1]
    simp
  · rw [if_neg h1, ← List.getElem!_eq_getElem?_getD, hT _ hm, if_neg (Ne.symm h1)]
    simp

theorem last_block_loop.spec (msg : Slice U8) (off : Usize) (b : Array U8 200#usize) (i : Usize)
    (hoff : off.val ≤ msg.length) (hrem : msg.length - off.val ≤ 200) (hi : i.val ≤ msg.length - off.val)
    (hinv : ∀ k < 200, (b.val[k]!).bv = if k < i.val then (msgBytes msg)[off.val + k]! else 0) :
    last_block_loop msg off b i ⦃ r =>
      ∀ k < 200, (r.val[k]!).bv = if k < msg.length - off.val then (msgBytes msg)[off.val + k]! else 0 ⦄ := by
  unfold last_block_loop
  step*
  · intro k hk
    subst a_post
    by_cases hki : k = i.val
    · subst hki
      simp_lists
      simp [*, show i.val < msg.length - off.val by scalar_tac]
    · have := hinv k hk
      simp_lists at this ⊢
      rw [this]
      by_cases hlt : k < i.val
      · simp [hlt, show k < i5.val by scalar_tac]
      · simp [hlt, show ¬ k < i5.val by scalar_tac]
  · intro k hk
    rw [hinv k hk, show i.val = msg.length - off.val by scalar_tac]
termination_by msg.length - off.val - i.val
decreasing_by scalar_decr_tac

@[step] theorem last_block.spec (msg : Slice U8) (off rate : Usize) (ds : U8) (hoff : off.val ≤ msg.length)
    (hrem : msg.length - off.val < rate.val) (hr : rate.val ≤ 200) :
    last_block msg off rate ds ⦃ r =>
      (bytes r).take rate.val = (msgBytes msg).drop off.val ++ padTail (rate.val - (msg.length - off.val)) ds.bv ⦄ := by
  unfold last_block
  step with last_block_loop.spec msg off (Array.repeat 200#usize 0#u8) 0#usize hoff (by omega) (by simp)
    (by intro k hk; simp only [md.zeros_get]; simp) as ⟨ b1, hb1 ⟩
  step*
  have hrem' : i1.val = msg.length - off.val := by scalar_tac
  have hlenD : ((msgBytes msg).drop off.val).length = msg.length - off.val := by simp [msgBytes, Slice.length]
  apply list_ext_getElem! (n := rate.val) (by simp [bytes]; omega)
    (by rw [List.length_append, padTail_length _ _ (by omega), hlenD]; omega)
  intro k hk
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos hk, ← List.getElem!_eq_getElem?_getD,
    bytes_getElem! _ _ (by simp; omega), getElem!_append', hlenD]
  simp only [r_post, b2_post]
  have hdrop : ∀ j < msg.length - off.val, ((msgBytes msg).drop off.val)[j]! = (msgBytes msg)[off.val + j]! := by
    intro j hj
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  by_cases hk1 : k = i2.val
  · subst hk1
    simp_lists
    rw [if_neg (by scalar_tac), padTail_get _ _ _ (by scalar_tac),
      if_pos (show i2.val - (msg.length - off.val) = rate.val - (msg.length - off.val) - 1 by scalar_tac)]
    simp only [i4_post1, i3_post, b2_post]
    by_cases h0 : i2.val = i1.val
    · simp_lists [h0]
      rw [if_pos (by scalar_tac)]
      rfl
    · simp_lists
      have := hb1 i2.val (by scalar_tac)
      rw [if_neg (by scalar_tac)] at this
      simp_lists at this
      simp only [this, if_neg (show ¬ (i2.val - ((↑msg : List U8).length - off.val) = 0) by scalar_tac)]
      rfl
  · simp_lists
    by_cases hlt : k < msg.length - off.val
    · rw [if_pos hlt]
      have hne : k ≠ i1.val := by scalar_tac
      simp_lists [hne]
      have := hb1 k (by scalar_tac)
      rw [if_pos hlt] at this
      simp_lists at this ⊢
      simp only [this, hdrop k hlt]
    · rw [if_neg hlt, padTail_get _ _ _ (by scalar_tac), if_neg (show ¬ k - (msg.length - off.val) =
        rate.val - (msg.length - off.val) - 1 by scalar_tac)]
      by_cases h0 : k = i1.val
      · simp_lists [h0]
        rw [if_pos (by scalar_tac)]
        simp
      · simp_lists
        have := hb1 k (by scalar_tac)
        rw [if_neg hlt] at this
        simp_lists at this
        simp only [this, if_neg (show ¬ (k - ((↑msg : List U8).length - off.val) = 0) by scalar_tac)]
        simp

/-! ### Absorbing -/

/-- One absorbing step: S := f(S ⊕ (B ‖ 0ᶜ)). -/
def absorbStep (rate : Nat) (A : List Lane) (B : List Spec.Byte) : List Lane :=
  keccakF (List.zipWith (· ^^^ ·) A (blockLanes rate B))

theorem keccak_loop0.spec (rate : Usize) (msg : Slice U8) (s : Array U64 25#usize) (off : Usize)
    (hr8 : rate.val % 8 = 0) (hr : rate.val ≤ 200) (hr0 : 0 < rate.val) (hoff : off.val ≤ msg.length)
    (hmod : off.val % rate.val = 0)
    (hs : ls s = (blocks rate.val ((msgBytes msg).take off.val)).foldl (absorbStep rate.val) (List.replicate 25 0)) :
    keccak_loop0 rate msg s off ⦃ s' off' => off'.val % rate.val = 0 ∧ off'.val ≤ msg.length ∧
      msg.length - off'.val < rate.val ∧
      ls s' = (blocks rate.val ((msgBytes msg).take off'.val)).foldl (absorbStep rate.val) (List.replicate 25 0) ⦄ := by
  unfold keccak_loop0
  simp only [step_simps]
  let* ⟨ i1, i1_post, i1_post1 ⟩ ← Usize.sub_spec
  spec_split
  · have hb : off.val + rate.val ≤ msg.length := by scalar_tac
    let* ⟨ a, a_post ⟩ ← xor_block.spec
    let* ⟨ s1, s1_post ⟩ ← permute.spec
    let* ⟨ off1, off1_post ⟩ ← Usize.add_spec
    have hs1 : ls s1 = (blocks rate.val ((msgBytes msg).take off1.val)).foldl (absorbStep rate.val)
        (List.replicate 25 0) := by
      rw [s1_post, a_post, off1_post, md.blocks_take_succ _ _ hmod (by simp [msgBytes, Slice.length] at hb ⊢; omega)
        hr0, List.foldl_append, ← hs]
      rfl
    step with keccak_loop0.spec rate msg s1 off1 hr8 hr hr0 (by scalar_tac)
      (by rw [off1_post, Nat.add_mod_right]; exact hmod) hs1 as ⟨ s', off', h1, h2, h3, h4 ⟩
    exact ⟨h1, h2, h3, h4⟩
  · simp only [step_simps]
    exact ⟨hmod, hoff, by scalar_tac, hs⟩
termination_by msg.length - off.val
decreasing_by scalar_decr_tac

theorem blocks_exact (n : Nat) (X : List Spec.Byte) (hn : 0 < n) (hX : X.length = n) : blocks n X = [X] := by
  simp [blocks, hX, Nat.div_self hn, List.take_of_length_le (show X.length ≤ n by omega)]

/-- The padded message in blocks: the message's full blocks, then the last block. -/
theorem pad_blocks (rate : Nat) (ds : Spec.Byte) (M : List Spec.Byte) (off : Nat) (hr0 : 0 < rate)
    (hmod : off % rate = 0) (hoff : off ≤ M.length) (hrem : M.length - off < rate) :
    blocks rate (pad rate ds M) =
      blocks rate (M.take off) ++ [M.drop off ++ padTail (rate - (M.length - off)) ds] := by
  have hq : rate - M.length % rate = rate - (M.length - off) := by
    congr 1
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    have h1 : M.length = rate * q + (M.length - rate * q) := by omega
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
    omega
  have hp : pad rate ds M = M.take off ++ (M.drop off ++ padTail (rate - (M.length - off)) ds) := by
    rw [← List.append_assoc, List.take_append_drop, pad, hq]
    rfl
  rw [hp, md.blocks_append _ _ (by rw [List.length_take, Nat.min_eq_left hoff]; exact hmod) hr0,
    blocks_exact rate (M.drop off ++ padTail (rate - (M.length - off)) ds) hr0
      (by rw [List.length_append, padTail_length _ _ (by omega)]; simp; omega)]

/-! ### Squeezing -/

theorem flatMap_length_const {α β} (f : α → List β) (c : Nat) (hf : ∀ a, (f a).length = c) (l : List α) :
    (l.flatMap f).length = c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, hf, ih, List.length_cons]; ring

theorem flatMap_get {α β} [Inhabited α] [Inhabited β] (f : α → List β) (c : Nat) (hf : ∀ a, (f a).length = c)
    (l : List α) (i b : Nat) (hi : i < l.length) (hb : b < c) : (l.flatMap f)[c * i + b]! = (f l[i]!)[b]! := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    simp only [List.flatMap_cons, getElem!_append', hf]
    cases i with
    | zero => simp [hb]
    | succ i =>
      rw [Nat.mul_succ, if_neg (by omega), show c * i + c + b - c = c * i + b by omega,
        ih i (by simp at hi; omega)]
      simp

theorem rnd_length (A : List Lane) (i : Nat) : (rnd A i).length = 25 := by
  simp [rnd, iota, Spec.Keccak.chi]

theorem foldl_rnd_length (l : List Nat) (A : List Lane) (hA : A.length = 25) : (l.foldl rnd A).length = 25 := by
  induction l generalizing A with
  | nil => simpa
  | cons i l ih => exact ih _ (rnd_length A i)

theorem repeat_length (j : Nat) (A : List Lane) (hA : A.length = 25) : (Nat.repeat keccakF j A).length = 25 := by
  induction j with
  | zero => exact hA
  | succ j ih => exact foldl_rnd_length _ _ ih

theorem toBytes_length (A : List Lane) (hA : A.length = 25) : (toBytes A).length = 200 := by
  rw [toBytes, flatMap_length_const _ 8 (by simp [u64ToLE]), hA]

theorem toBytes_get (A : List Lane) (hA : A.length = 25) (p : Nat) (hp : p < 200) :
    (toBytes A)[p]! = A[p / 8]!.extractLsb' (8 * (p % 8)) 8 := by
  have h := flatMap_get u64ToLE 8 (by simp [u64ToLE]) A (p / 8) (p % 8) (by omega) (by omega)
  rw [show 8 * (p / 8) + p % 8 = p by omega] at h
  rw [toBytes, h, u64ToLE, map_range_get _ _ _ (by omega)]

/-- The output stream: the first `rate` bytes of S, f(S), f(f(S)), … for n blocks. -/
def stream (rate : Nat) (S : List Lane) (n : Nat) : List Spec.Byte :=
  (List.range n).flatMap fun j => (toBytes (Nat.repeat keccakF j S)).take rate

theorem stream_get (rate : Nat) (S : List Lane) (hS : S.length = 25) (hr : rate ≤ 200) (hr0 : 0 < rate)
    (n k : Nat) (hk : k < rate * n) :
    (stream rate S n)[k]! = (toBytes (Nat.repeat keccakF (k / rate) S))[k % rate]! := by
  have hlen : ∀ j, ((toBytes (Nat.repeat keccakF j S)).take rate).length = rate := by
    intro j; rw [List.length_take, toBytes_length _ (repeat_length _ _ hS)]; omega
  have hkq : k / rate < n := Nat.div_lt_of_lt_mul (Nat.mul_comm rate n ▸ hk)
  have h := flatMap_get (fun j => (toBytes (Nat.repeat keccakF j S)).take rate) rate hlen (List.range n)
    (k / rate) (k % rate) (by simp; omega) (Nat.mod_lt _ hr0)
  rw [Nat.div_add_mod] at h
  rw [stream, h]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, Nat.mod_lt _ hr0, hkq]

theorem div_step_boundary (k r : Nat) (hk : 0 < k) (hm : k % r = 0) (hr : 0 < r) : (k - 1) / r + 1 = k / r := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hm
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have hrq : r ≤ r * q := Nat.le_mul_of_pos_right r hq
  rw [Nat.mul_div_cancel_left _ hr]
  have e1 : (q - 1) * r = r * q - r := by rw [Nat.sub_one_mul, Nat.mul_comm]
  have e2 : (q - 1 + 1) * r = r * q := by rw [Nat.sub_add_cancel hq, Nat.mul_comm]
  have : (r * q - 1) / r = q - 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [e1]; omega
    · rw [e2]; omega
  omega

theorem div_step_inside (k r : Nat) (hk : 0 < k) (hm : k % r ≠ 0) (hr : 0 < r) : (k - 1) / r = k / r := by
  have h1 := Nat.div_add_mod k r
  have h2 := Nat.mod_lt k hr
  generalize k / r = q at *
  generalize hmm : k % r = m at *
  have h3 : k - 1 = r * q + (m - 1) := by omega
  rw [h3, Nat.mul_add_div hr, Nat.div_eq_of_lt (show m - 1 < r by omega), Nat.add_zero]

@[step] theorem squeeze_state.spec (s : Array U64 25#usize) (k rate : Usize) (S : List Lane) (hr0 : 0 < rate.val)
    (hs : ls s = Nat.repeat keccakF (if k.val = 0 then 0 else (k.val - 1) / rate.val) S) :
    squeeze_state s k rate ⦃ s1 => ls s1 = Nat.repeat keccakF (k.val / rate.val) S ⦄ := by
  unfold squeeze_state
  split
  · have hk0 : k.val ≠ 0 := by scalar_tac
    rw [if_neg hk0] at hs
    step*
    · rw [s1_post, hs, ← div_step_boundary k.val rate.val (by omega) (by scalar_tac) hr0]
      rfl
    · rw [hs, div_step_inside k.val rate.val (by omega) (by scalar_tac) hr0]
  · simp only [WP.spec_ok]
    have hk0 : k.val = 0 := by scalar_tac
    rw [hs, if_pos hk0, hk0, Nat.zero_div]

theorem setWidth_shift (x : BitVec 64) (n : Nat) : (x >>> n).setWidth 8 = x.extractLsb' n 8 := by
  ext i hi; simp

@[step] theorem state_byte.spec (s : Array U64 25#usize) (p : Usize) (hp : p.val < 200) :
    state_byte s p ⦃ b => b.bv = (toBytes (ls s))[p.val]! ⦄ := by
  unfold state_byte
  step*
  rw [toBytes_get _ (by simp) _ hp, lane s _ (by simp; omega)]
  simp only [UScalar.cast_bv_eq, i4_post1, i1_post, i3_post, i2_post, i_post]
  simp_lists
  exact setWidth_shift _ _

theorem keccak_loop1.spec (rate outlen : Usize) (s : Array U64 25#usize) (out : alloc.vec.Vec U8) (k : Usize)
    (S : List Lane) (hr8 : rate.val % 8 = 0) (hr : rate.val ≤ 200) (hr0 : 0 < rate.val) (hS : S.length = 25)
    (hk : k.val ≤ outlen.val) (hmax : outlen.val ≤ Usize.max)
    (hs : ls s = Nat.repeat keccakF (if k.val = 0 then 0 else (k.val - 1) / rate.val) S)
    (ho : out.val.map (·.bv) = (stream rate.val S (outlen.val / rate.val + 1)).take k.val)
    (hlen : out.val.length = k.val) :
    keccak_loop1 rate outlen s out k ⦃ r =>
      r.val.map (·.bv) = (stream rate.val S (outlen.val / rate.val + 1)).take outlen.val ⦄ := by
  have hslen : outlen.val < rate.val * (outlen.val / rate.val + 1) := by
    have h1 := Nat.div_add_mod outlen.val rate.val
    have h2 := Nat.mod_lt outlen.val hr0
    rw [Nat.mul_add, Nat.mul_one]
    generalize outlen.val / rate.val = q at *
    generalize outlen.val % rate.val = m at *
    omega
  have hstl : (stream rate.val S (outlen.val / rate.val + 1)).length = rate.val * (outlen.val / rate.val + 1) := by
    have hc : ∀ j, ((toBytes (Nat.repeat keccakF j S)).take rate.val).length = rate.val := by
      intro j
      rw [List.length_take, toBytes_length _ (repeat_length _ _ hS)]
      omega
    rw [stream, flatMap_length_const _ rate.val hc]
    simp
  unfold keccak_loop1
  split
  · step with squeeze_state.spec s k rate S hr0 hs as ⟨ s1, hs1 ⟩
    let* ⟨ i, i_post ⟩ ← Usize.rem_spec
    step with state_byte.spec s1 i (by scalar_tac) as ⟨ b, hb ⟩
    step with alloc.vec.Vec.push_spec as ⟨ out1, hout1 ⟩
    let* ⟨ k1, k1_post ⟩ ← Usize.add_spec
    have hbk : b.bv = (stream rate.val S (outlen.val / rate.val + 1))[k.val]! := by
      rw [hb, hs1, stream_get _ _ hS hr hr0 _ _ (by scalar_tac), i_post]
    step with keccak_loop1.spec rate outlen s1 out1 k1 S hr8 hr hr0 hS (by scalar_tac) hmax
      (by rw [if_neg (by scalar_tac), hs1, k1_post]; simp)
      (by rw [hout1, k1_post, List.map_append, ho, verissl.bytes.take_succ _ _ (by scalar_tac)]; simp [hbk])
      (by rw [hout1, k1_post]; simp [hlen]) as ⟨ r, hr' ⟩
    exact hr'
  · simp only [WP.spec_ok]
    rw [ho, show k.val = outlen.val by scalar_tac]
termination_by outlen.val - k.val
decreasing_by scalar_decr_tac

/-! ### The whole sponge -/

theorem absorb_eq (rate : Nat) (P : List Spec.Byte) :
    Spec.Keccak.absorb rate P = (blocks rate P).foldl (absorbStep rate) (List.replicate 25 0) := rfl

theorem keccak_spec (rate : Usize) (ds : U8) (msg : Slice U8) (outlen : Usize)
    (hr8 : rate.val % 8 = 0) (hr : rate.val ≤ 200) (hr0 : 0 < rate.val) (hmax : outlen.val ≤ Usize.max) :
    keccak rate ds msg outlen ⦃ r => r.val.map (·.bv) = sponge rate.val ds.bv (msgBytes msg) outlen.val ⦄ := by
  unfold keccak
  have hz : ls (Array.repeat 25#usize (0#u64)) = List.replicate 25 0 := by simp [ls, Array.repeat_val]
  step with keccak_loop0.spec rate msg (Array.repeat 25#usize 0#u64) 0#usize hr8 hr hr0 (by simp) (by simp)
    (by rw [hz]; simp [blocks]) as ⟨ s1, off, h1, h2, h3, h4 ⟩
  step with last_block.spec msg off rate ds h2 h3 hr as ⟨ a, ha ⟩
  let* ⟨ s2, s2_post ⟩ ← Array.to_slice.step_spec
  step with xor_block.spec s1 s2 0#usize rate hr8 hr (by rw [s2_post]; simp [Slice.length, Array.to_slice]; omega)
    as ⟨ a1, ha1 ⟩
  step with permute.spec as ⟨ s3, hs3 ⟩
  have hS : ls s3 = Spec.Keccak.absorb rate.val (pad rate.val ds.bv (msgBytes msg)) := by
    rw [absorb_eq, pad_blocks _ _ _ off.val hr0 h1 (by simp [msgBytes, Slice.length] at h2 ⊢; omega)
      (by simp [msgBytes, Slice.length] at h3 ⊢; omega), List.foldl_append, ← h4]
    simp only [List.foldl_cons, List.foldl_nil, absorbStep]
    rw [hs3, ha1, s2_post]
    have hsb : msgBytes (Array.to_slice a) = bytes a := by simp [msgBytes, bytes, Array.to_slice]
    rw [hsb, List.drop_zero, ha, msgBytes_length]
  step with keccak_loop1.spec rate outlen s3 (alloc.vec.Vec.new U8) 0#usize (ls s3) hr8 hr hr0 (by simp)
    (by simp) hmax (by simp; rfl) (by simp [alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new]) as ⟨ r, hr' ⟩
  rw [hr', sponge, ← hS]
  rfl

end verissl.keccak
