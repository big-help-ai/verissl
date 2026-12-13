import Verissl.Proofs.Hmac
import Verissl.Spec.Hkdf
open Aeneas Aeneas.Std Result

/-!
# HKDF-SHA256

Proofs that the Aeneas translation of `src/hkdf.rs` computes `Spec.Hkdf.extract` and
`Spec.Hkdf.expand`. Each HMAC call is discharged by `hmac.hmac_sha256_spec`; what is left is the
loop that chains the blocks T(1), T(2), … and the final cut to L bytes.
-/

namespace verissl.hkdf
open Spec
open verissl.sha256 (bytes msgBytes)

/-- A byte vector as the spec sees it. -/
abbrev vbytes (v : alloc.vec.Vec U8) : List Spec.Byte := v.val.map (·.bv)

/-- T(1) ‖ … ‖ T(k). -/
def Tcat (PRK info : List Spec.Byte) (k : Nat) : List Spec.Byte :=
  (List.range k).flatMap fun i => Hkdf.T PRK info (i + 1)

theorem Tcat_succ (PRK info : List Spec.Byte) (k : Nat) :
    Tcat PRK info (k + 1) = Tcat PRK info k ++ Hkdf.T PRK info (k + 1) := by
  simp [Tcat, List.range_succ, List.flatMap_append]

theorem cast_u8_bv (i : Usize) : (UScalar.cast .U8 i).bv = BitVec.ofNat 8 i.val := by
  apply BitVec.eq_of_toNat_eq
  simp [UScalar.cast_bv_eq]

@[step] theorem extract_spec (salt ikm : Slice U8) (hsalt : 8 * salt.length < 2 ^ 64)
    (hikm : 8 * (ikm.length + 64) < 2 ^ 64) (hvec : ikm.length + 64 ≤ Usize.max) :
    extract salt ikm ⦃ r => bytes r = Hkdf.extract (msgBytes salt) (msgBytes ikm) ⦄ := by
  unfold extract Hkdf.extract
  exact hmac.hmac_sha256_spec salt ikm hsalt hikm hvec

theorem expand_blocks_loop.spec (prk info : Slice U8) (n : Usize) (okm t : alloc.vec.Vec U8)
    (i : Usize) (hprk : 8 * prk.length < 2 ^ 64)
    (hinfo : 8 * (info.length + 97) < 2 ^ 64) (hinfo' : info.length + 97 ≤ Usize.max)
    (hn : n.val ≤ 255) (hi1 : 1 ≤ i.val) (hi : i.val ≤ n.val + 1)
    (hokm : vbytes okm = Tcat (msgBytes prk) (msgBytes info) (i.val - 1))
    (hokm_len : okm.val.length = 32 * (i.val - 1))
    (ht : vbytes t = Hkdf.T (msgBytes prk) (msgBytes info) (i.val - 1))
    (ht_len : t.val.length ≤ 32) :
    expand_blocks_loop prk info n okm t i ⦃ r =>
      vbytes r = Tcat (msgBytes prk) (msgBytes info) n.val ∧ r.val.length = 32 * n.val ⦄ := by
  unfold expand_blocks_loop
  split
  · simp only [lift]
    step with bytes.append.spec t info (by scalar_tac) as ⟨ input, hinput ⟩
    step with alloc.vec.Vec.push_spec as ⟨ input1, hinput1 ⟩
    have hs : (alloc.vec.Vec.deref input1).val = input1.val := by simp [alloc.vec.Vec.deref]
    have hslen : (alloc.vec.Vec.deref input1).length ≤ info.length + 33 := by
      simp only [Slice.length, hs, hinput1, hinput, List.length_append, List.length_singleton]
      simp [Slice.length] at *; omega
    step with hmac.hmac_sha256_spec prk (alloc.vec.Vec.deref input1) hprk (by omega) (by omega)
      as ⟨ block, hblock ⟩
    have hb : (Array.to_slice block).val = block.val := by simp [Array.to_slice]
    step with bytes.append.spec as ⟨ t1, ht1 ⟩
    step with bytes.append.spec as ⟨ okm1, hokm1 ⟩
    step as ⟨ i2, hi2 ⟩
    have hTi : Hkdf.T (msgBytes prk) (msgBytes info) i.val = bytes block := by
      obtain ⟨k, hk⟩ : ∃ k, i.val = k + 1 := ⟨i.val - 1, by omega⟩
      rw [hblock, hk, Hkdf.T, ← show i.val - 1 = k by omega, ← ht]
      simp only [msgBytes, hs, hinput1, hinput, List.map_append, List.map_cons, List.map_nil,
        cast_u8_bv, hk]
      rfl
    step with expand_blocks_loop.spec as ⟨ r, hr, hrlen ⟩
    case hokm =>
      rw [hi2, show i.val + 1 - 1 = (i.val - 1) + 1 by omega, Tcat_succ,
        show i.val - 1 + 1 = i.val by omega, hTi, ← hokm]
      simp only [vbytes, hokm1, hb, List.map_append]
    case hokm_len => simp [hokm1, hb, hokm_len, hi2]; omega
    case ht_len => simp [ht1, hb]
    exact ⟨hr, hrlen⟩
  · simp only [WP.spec_ok]
    have : i.val - 1 = n.val := by scalar_tac
    rw [← this]
    exact ⟨hokm, hokm_len⟩
termination_by n.val + 1 - i.val
decreasing_by scalar_decr_tac

theorem expand_spec (prk info : Slice U8) (len : Usize) (hlen : len.val ≤ 255 * 32)
    (hprk : 8 * prk.length < 2 ^ 64)
    (hinfo : 8 * (info.length + 97) < 2 ^ 64) (hinfo' : info.length + 97 ≤ Usize.max) :
    expand prk info len ⦃ r =>
      vbytes r = Hkdf.expand (msgBytes prk) (msgBytes info) len.val ⦄ := by
  unfold expand expand_blocks
  have hmax : MAX_LEN.val = 8160 := by simp [MAX_LEN]
  step
  step as ⟨ i, hi ⟩
  step as ⟨ n, hn ⟩
  step with expand_blocks_loop.spec as ⟨ all, hall, hall_len ⟩
  all_goals try (first | scalar_tac | simp [Tcat, Hkdf.T])
  have hs : (alloc.vec.Vec.deref all).val = all.val := by simp [alloc.vec.Vec.deref]
  step with bytes.append_prefix.spec as ⟨ r, hr ⟩
  have hN : (len.val + Hkdf.HashLen - 1) / Hkdf.HashLen = n.val := by
    simp only [Hkdf.HashLen]; omega
  simp only [vbytes] at hall ⊢
  rw [hr, hs, Hkdf.expand]
  simp only [hN]
  simp [List.map_take, hall, Tcat]

end verissl.hkdf
