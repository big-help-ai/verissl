import Verissl.Proofs.Chacha20
import Verissl.Proofs.Poly1305
import Verissl.Spec.Aead
open Aeneas Aeneas.Std Result

/-!
# ChaCha20-Poly1305

Proofs that the Aeneas translation of `src/aead.rs` computes `Spec.Aead.aeadEncrypt` and
`Spec.Aead.aeadDecrypt`. ChaCha20 and Poly1305 are discharged by their own theorems; what is left
is the one-time key, the padded Poly1305 input, and the tag comparison.
-/

namespace verissl.aead
open Spec Spec.Aead
open verissl.sha256 (bytes msgBytes list_ext_getElem!)
open verissl.bytes (vbytes take_succ)

theorem bytes_getElem! {n : Usize} (a : Array U8 n) (k : Nat) (hk : k < n.val) :
    (bytes a)[k]! = (a.val[k]!).bv := by
  have : k < a.val.length := by simp; omega
  simp [bytes, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem this]

/-! ## The one-time key -/

theorem poly1305_key_gen_loop.spec (b : Array U8 64#usize) (otk : Array U8 32#usize) (i : Usize)
    (hi : i.val ≤ 32) (hinv : ∀ k < i.val, otk.val[k]! = b.val[k]!) :
    poly1305_key_gen_loop b otk i ⦃ r => ∀ k < 32, r.val[k]! = b.val[k]! ⦄ := by
  unfold poly1305_key_gen_loop
  split
  · step*
    intro k hk
    by_cases hki : k = i.val
    · subst hki; simp_lists [*]
    · have := hinv k (by omega)
      simp_lists [*]
      simp_lists at this
      exact this
  · simp only [WP.spec_ok]
    intro k hk
    exact hinv k (by scalar_tac)
termination_by 32 - i.val
decreasing_by scalar_decr_tac

@[step] theorem poly1305_key_gen.spec (key : Array U8 32#usize) (nonce : Array U8 12#usize) :
    poly1305_key_gen key nonce ⦃ r => bytes r = poly1305KeyGen (bytes key) (bytes nonce) ⦄ := by
  unfold poly1305_key_gen
  step with chacha20.block.spec as ⟨ b, hb ⟩
  step with poly1305_key_gen_loop.spec b _ 0#usize (by simp) (by simp) as ⟨ r, hr ⟩
  have h0 : (0#u32 : U32).bv = 0 := rfl
  rw [poly1305KeyGen, ← h0, ← hb]
  apply list_ext_getElem! (n := 32) (by simp [bytes]) (by simp [bytes])
  intro k hk
  rw [chacha20.getElem!_take _ _ _ hk, bytes_getElem! r k (by simp; omega),
    bytes_getElem! b k (by simp; omega), hr k hk]

/-! ## The Poly1305 input -/

theorem pad16_eq (x : List Spec.Byte) : Aead.pad16 x = List.replicate ((16 - x.length % 16) % 16) 0 := by
  unfold Aead.pad16
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; congr 1; omega

theorem pad16_loop.spec (v : alloc.vec.Vec U8) (n i : Usize) (pre : List U8)
    (hn : pre.length + n.val ≤ Usize.max) (hi : i.val ≤ n.val)
    (hv : v.val = pre ++ List.replicate i.val 0#u8) :
    pad16_loop v n i ⦃ r => r.val = pre ++ List.replicate n.val 0#u8 ⦄ := by
  unfold pad16_loop
  split
  · step*
    rw [v1_post, hv, i1_post, List.replicate_succ', List.append_assoc]
  · simp only [WP.spec_ok]
    rw [hv, show i.val = n.val by scalar_tac]
termination_by n.val - i.val
decreasing_by scalar_decr_tac

@[step] theorem pad16.spec (v : alloc.vec.Vec U8) (h : v.val.length + 15 ≤ Usize.max) :
    pad16 v ⦃ r => vbytes r = vbytes v ++ Aead.pad16 (vbytes v) ⦄ := by
  unfold pad16
  step*
  step with pad16_loop.spec v n 0#usize v.val (by scalar_tac) (by simp) (by simp) as ⟨ r, hr ⟩
  rw [pad16_eq]
  simp only [vbytes, hr, List.map_append, List.map_replicate, List.length_map]
  congr 2; scalar_tac

theorem push_le64_loop.spec (v : alloc.vec.Vec U8) (x : U64) (i : Usize) (pre : List Spec.Byte)
    (hpre : pre.length + 8 ≤ Usize.max) (hi : i.val ≤ 8)
    (hv : vbytes v = pre ++ (numTo8LeBytes x.val).take i.val) :
    push_le64_loop v x i ⦃ r => vbytes r = pre ++ numTo8LeBytes x.val ⦄ := by
  unfold push_le64_loop
  split
  · have hlen : v.val.length = pre.length + i.val := by
      have := congrArg List.length hv
      simp [numTo8LeBytes] at this; omega
    step*
    rw [vbytes, v1_post, List.map_append, ← vbytes, hv, i4_post,
      take_succ _ _ (by simp [numTo8LeBytes]; scalar_tac), List.append_assoc]
    congr 2
    simp only [List.map_cons, List.map_nil, numTo8LeBytes, List.getElem!_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (show i.val < 8 by scalar_tac), Option.map_some,
      Option.getD_some, List.cons.injEq, and_true]
    rw [i3_post]
    apply BitVec.eq_of_toNat_eq
    simp [i2_post, Nat.shiftRight_eq_div_pow, i1_post, pow_mul]
  · simp only [WP.spec_ok]
    rw [hv, show i.val = 8 by scalar_tac, List.take_of_length_le (by simp [numTo8LeBytes])]
termination_by 8 - i.val
decreasing_by scalar_decr_tac

@[step] theorem push_le64.spec (v : alloc.vec.Vec U8) (x : U64) (h : v.val.length + 8 ≤ Usize.max) :
    push_le64 v x ⦃ r => vbytes r = vbytes v ++ numTo8LeBytes x.val ⦄ := by
  unfold push_le64
  step with push_le64_loop.spec v x 0#usize (vbytes v) (by simpa [vbytes] using h) (by simp)
    (by simp) as ⟨ r, hr ⟩
  exact hr

theorem numTo8LeBytes_mod (n : Nat) : numTo8LeBytes (n % 2 ^ 64) = numTo8LeBytes n := by
  unfold numTo8LeBytes
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_range] at hi
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show (2 : Nat) ^ 8 = 256 from rfl, show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [pow_mul]; rfl]
  exact poly1305.byte_of_mod_pow n 64 i (by omega)

@[step] theorem mac_data.spec (aad ct : Slice U8) (h : aad.length + ct.length + 46 ≤ Usize.max) :
    mac_data aad ct ⦃ r => vbytes r = macData (msgBytes aad) (msgBytes ct) ⦄ := by
  unfold mac_data
  simp only [lift]
  step with bytes.append.spec as ⟨ v, hv ⟩
  step with pad16.spec as ⟨ v1, hv1 ⟩
  have hl1 : v1.val.length = aad.length + (16 - aad.length % 16) % 16 := by
    have := congrArg List.length hv1
    simp [vbytes, hv, pad16_eq] at this; simp [Slice.length]; omega
  step with bytes.append.spec as ⟨ v2, hv2 ⟩
  step with pad16.spec as ⟨ v3, hv3 ⟩
  have hl3 : v3.val.length = v2.val.length + (16 - v2.val.length % 16) % 16 := by
    have := congrArg List.length hv3
    simp [vbytes, pad16_eq] at this; omega
  step with push_le64.spec as ⟨ v4, hv4 ⟩
  have hl4 : v4.val.length = v3.val.length + 8 := by
    have := congrArg List.length hv4
    simpa [vbytes, numTo8LeBytes] using this
  step with push_le64.spec as ⟨ v5, hv5 ⟩
  rw [hv5, hv4, hv3, macData]
  have e1 : vbytes v2 = msgBytes aad ++ Aead.pad16 (msgBytes aad) ++ msgBytes ct := by
    rw [vbytes, hv2, List.map_append, ← vbytes, hv1, vbytes, hv]; simp [msgBytes]
  have e2 : Aead.pad16 (vbytes v2) = Aead.pad16 (msgBytes ct) := by
    rw [pad16_eq, pad16_eq, e1]; congr 1; simp [pad16_eq, msgBytes]; omega
  rw [e2, e1, UScalar.cast_val_eq, UScalar.cast_val_eq]
  simp only [UScalarTy.numBits, numTo8LeBytes_mod, List.append_assoc, msgBytes, List.length_map]
  rfl

/-! ## The tag comparison -/

theorem tags_equal_loop.spec (a b : Array U8 16#usize) (d : U8) (i : Usize) (hi : i.val ≤ 16)
    (hd : d.val = 0 ↔ ∀ k < i.val, a.val[k]! = b.val[k]!) :
    tags_equal_loop a b d i ⦃ r => r.val = 0 ↔ ∀ k < 16, a.val[k]! = b.val[k]! ⦄ := by
  unfold tags_equal_loop
  split
  · step*
    rw [d1_post, UScalar.val_or, Nat.or_eq_zero_iff, hd, i3_post, UScalar.val_xor, Nat.xor_eq_zero_iff,
      i1_post, i2_post]
    constructor
    · rintro ⟨hk, he⟩ k hk'
      by_cases hki : k = i.val
      · subst hki
        rw [getElem!_pos _ _ (by simp; scalar_tac), getElem!_pos _ _ (by simp; scalar_tac)]
        exact UScalar.eq_of_val_eq he
      · exact hk k (by scalar_tac)
    · intro h
      refine ⟨fun k hk => h k (by scalar_tac), ?_⟩
      have := h i.val (by scalar_tac)
      rw [getElem!_pos _ _ (by simp; scalar_tac), getElem!_pos _ _ (by simp; scalar_tac)] at this
      rw [this]
  · simp only [WP.spec_ok]
    rw [hd, show i.val = 16 by scalar_tac]
termination_by 16 - i.val
decreasing_by scalar_decr_tac

@[step] theorem tags_equal.spec (a b : Array U8 16#usize) :
    tags_equal a b ⦃ r => r = true ↔ bytes a = bytes b ⦄ := by
  unfold tags_equal
  step with tags_equal_loop.spec a b 0#u8 0#usize (by simp) (by simp) as ⟨ d, hd ⟩
  simp only [decide_eq_true_eq]
  rw [show d = 0#u8 ↔ d.val = 0 from ⟨fun h => by simp [h], fun h => UScalar.eq_of_val_eq (by simp [h])⟩,
    hd]
  constructor
  · intro h
    apply list_ext_getElem! (n := 16) (by simp [bytes]) (by simp [bytes])
    intro k hk
    rw [bytes_getElem! a k (by simpa using hk), bytes_getElem! b k (by simpa using hk), h k hk]
  · intro h k hk
    have := congrArg (·[k]!) h
    simp only [bytes_getElem! a k (by simpa using hk), bytes_getElem! b k (by simpa using hk)] at this
    exact (UScalar.eq_equiv_bv_eq _ _).mpr this

/-! ## Sealing and opening -/

theorem deref_msgBytes (v : alloc.vec.Vec U8) : msgBytes (alloc.vec.Vec.deref v) = vbytes v := by
  simp [msgBytes, vbytes, alloc.vec.Vec.deref]

theorem one_bv : U32.bv 1#u32 = 1 := rfl

@[step] theorem «seal».spec (key : Array U8 32#usize) (nonce : Array U8 12#usize) (aad pt : Slice U8)
    (h : aad.length + pt.length + 46 ≤ Usize.max) :
    «seal» key nonce aad pt ⦃ r => (vbytes r.1, bytes r.2) =
      aeadEncrypt (bytes key) (bytes nonce) (msgBytes aad) (msgBytes pt) ⦄ := by
  unfold «seal»
  step with poly1305_key_gen.spec as ⟨ otk, hotk ⟩
  step with chacha20.encrypt.spec as ⟨ ct, hct ⟩
  have hctlen : ct.val.length = pt.length := by
    have := congrArg List.length hct
    simpa [vbytes, chacha20.encrypt_length, msgBytes] using this
  step with mac_data.spec as ⟨ v, hv ⟩
  · simp [alloc.vec.Vec.deref, Slice.length, hctlen] at *; omega
  step with poly1305.poly1305.spec as ⟨ tag, htag ⟩
  rw [aeadEncrypt, htag, deref_msgBytes, hv, deref_msgBytes, hotk, hct, one_bv]

@[step] theorem «open».spec (key : Array U8 32#usize) (nonce : Array U8 12#usize) (aad ct : Slice U8)
    (tag : Array U8 16#usize) (h : aad.length + ct.length + 46 ≤ Usize.max) :
    «open» key nonce aad ct tag ⦃ r => r.map vbytes =
      aeadDecrypt (bytes key) (bytes nonce) (msgBytes aad) (msgBytes ct) (bytes tag) ⦄ := by
  unfold «open»
  step with poly1305_key_gen.spec as ⟨ otk, hotk ⟩
  step with mac_data.spec as ⟨ v, hv ⟩
  step with poly1305.poly1305.spec as ⟨ expected, hexp ⟩
  step with tags_equal.spec as ⟨ b, hb ⟩
  rw [deref_msgBytes, hv, hotk] at hexp
  rw [aeadDecrypt, ← hexp]
  split
  · rename_i hbt
    step with chacha20.encrypt.spec as ⟨ pt, hpt ⟩
    rw [if_pos (hb.mp hbt)]
    simp [hpt]
  · rename_i hbf
    simp only [WP.spec_ok, Option.map_none]
    rw [if_neg (fun e => hbf (hb.mpr e))]

end verissl.aead
