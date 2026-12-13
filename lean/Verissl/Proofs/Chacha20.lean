import Verissl.Proofs.Chacha20Block
import Verissl.Proofs.Bytes
open Aeneas Aeneas.Std Result

/-!
# ChaCha20: encryption

Proofs that the Aeneas translation of `encrypt` in `src/chacha20.rs` computes
`Spec.Chacha20.encrypt`. The Rust XORs one byte at a time and fetches a new key stream block every
64 bytes; the spec XORs whole blocks and then a partial one. `encrypt_getElem!` shows they agree
byte by byte.
-/

namespace verissl.chacha20
open Spec Spec.Chacha20
open verissl.sha256 (words bytes msgBytes list_ext_getElem! getElem!_append' flatMap4_length)
open verissl.bytes (vbytes take_succ)

/-! ## The spec, byte by byte -/

theorem innerBlock_length (s : List Word) : (innerBlock s).length = s.length := by
  simp [innerBlock, QUARTERROUND]

theorem rounds_length (s : List Word) (n : Nat) :
    ((List.range n).foldl (fun s _ => innerBlock s) s).length = s.length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rounds_succ, innerBlock_length, ih]

@[simp] theorem block_length (key : List Spec.Byte) (counter : Word) (nonce : List Spec.Byte) :
    (Chacha20.block key counter nonce).length = 64 := by
  simp [Chacha20.block, flatMap4_length wordToLE wordToLE_length, rounds_length, initState_length]

theorem flatMap_chunks_length (g : Nat → List Spec.Byte) (m : Nat)
    (hg : ∀ j < m, (g j).length = 64) : ((List.range m).flatMap g).length = 64 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun j hj => hg j (by omega))]
    simp [hg m (by omega)]; ring

/-- Element `k` of chunks that all have length 64. -/
theorem flatMap_chunks_getElem! (g : Nat → List Spec.Byte) (m k : Nat)
    (hg : ∀ j < m, (g j).length = 64) (hk : k < 64 * m) :
    ((List.range m).flatMap g)[k]! = (g (k / 64))[k % 64]! := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, getElem!_append',
      flatMap_chunks_length g m (fun j hj => hg j (by omega))]
    split
    · exact ih (fun j hj => hg j (by omega)) (by omega)
    · have hq : k / 64 = m := by omega
      simp [hq, show k - 64 * m = k % 64 by omega]

theorem getElem!_take (l : List Spec.Byte) (n i : Nat) (hi : i < n) : (l.take n)[i]! = l[i]! := by
  simp [List.getElem!_eq_getElem?_getD, hi]

theorem getElem!_drop (l : List Spec.Byte) (a i : Nat) : (l.drop a)[i]! = l[a + i]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]

theorem zipWith_xor_get (l ks : List Spec.Byte) (i : Nat) (h₁ : i < l.length) (h₂ : i < ks.length) :
    (List.zipWith (· ^^^ ·) l ks)[i]! = l[i]! ^^^ ks[i]! :=
  zipWith_get _ _ _ _ h₁ h₂

/-- Byte `k` of the ciphertext is byte `k` of the plaintext XOR byte `k mod 64` of key stream
block `counter + ⌊k / 64⌋`. -/
theorem encrypt_getElem! (key : List Spec.Byte) (counter : Word) (nonce P : List Spec.Byte)
    (k : Nat) (hk : k < P.length) :
    (Chacha20.encrypt key counter nonce P)[k]! =
      P[k]! ^^^ (Chacha20.block key (counter + BitVec.ofNat 32 (k / 64)) nonce)[k % 64]! := by
  unfold Chacha20.encrypt
  dsimp only
  have hg : ∀ j < P.length / 64, (List.zipWith (· ^^^ ·) ((P.drop (64 * j)).take 64)
      (Chacha20.block key (counter + BitVec.ofNat 32 j) nonce)).length = 64 := by
    intro j hj; simp; omega
  rw [getElem!_append', flatMap_chunks_length _ _ hg]
  split
  · rw [flatMap_chunks_getElem! _ _ _ hg (by omega),
      zipWith_xor_get _ _ _ (by simp; omega) (by simp; omega), getElem!_take _ _ _ (by omega),
      getElem!_drop, show 64 * (k / 64) + k % 64 = k by omega]
  · have hr : P.length % 64 ≠ 0 := by omega
    have hq : k / 64 = P.length / 64 := by omega
    simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [getElem!_take _ _ _ (by omega),
      zipWith_xor_get _ _ _ (by simp; omega) (by simp; omega), getElem!_drop, hq,
      show 64 * (P.length / 64) + (k - 64 * (P.length / 64)) = k by omega,
      show k - 64 * (P.length / 64) = k % 64 by omega]

theorem encrypt_length (key : List Spec.Byte) (counter : Word) (nonce P : List Spec.Byte) :
    (Chacha20.encrypt key counter nonce P).length = P.length := by
  unfold Chacha20.encrypt
  dsimp only
  have hg : ∀ j < P.length / 64, (List.zipWith (· ^^^ ·) ((P.drop (64 * j)).take 64)
      (Chacha20.block key (counter + BitVec.ofNat 32 j) nonce)).length = 64 := by
    intro j hj; simp; omega
  rw [List.length_append, flatMap_chunks_length _ _ hg]
  split
  · simp; omega
  · simp; omega

/-! ## The Rust loop -/

theorem encrypt_loop.spec (key : Array U8 32#usize) (counter : U32) (nonce : Array U8 12#usize)
    (msg : Slice U8) (out : alloc.vec.Vec U8) (ks : Array U8 64#usize) (i : Usize)
    (hi : i.val ≤ msg.length)
    (hout : vbytes out =
      (Chacha20.encrypt (bytes key) counter.bv (bytes nonce) (msgBytes msg)).take i.val)
    (hks : i.val % 64 ≠ 0 →
      bytes ks = Chacha20.block (bytes key) (counter.bv + BitVec.ofNat 32 (i.val / 64)) (bytes nonce)) :
    encrypt_loop key counter nonce msg out ks i ⦃ r =>
      vbytes r = Chacha20.encrypt (bytes key) counter.bv (bytes nonce) (msgBytes msg) ⦄ := by
  unfold encrypt_loop
  dsimp only
  split
  · simp only [lift]
    step as ⟨ i2, hi2 ⟩
    have hif : (if i2 = 0#usize then do
          let i3 ← i / 64#usize
          block key (core.num.U32.wrapping_add counter (UScalar.cast UScalarTy.U32 i3)) nonce
        else ok ks) ⦃ ks1 => bytes ks1 =
          Chacha20.block (bytes key) (counter.bv + BitVec.ofNat 32 (i.val / 64)) (bytes nonce) ⦄ := by
      split
      · step*
      · simp only [WP.spec_ok]
        exact hks (by rename_i h; intro h'; apply h; scalar_tac)
    step with hif as ⟨ ks1, hks1 ⟩
    have hlen : (Chacha20.encrypt (bytes key) counter.bv (bytes nonce) (msgBytes msg)).length =
        msg.length := by rw [encrypt_length]; simp [msgBytes, Slice.length]
    have hout_len : out.val.length = i.val := by
      have := congrArg List.length hout
      simp only [vbytes, List.length_map, List.length_take, hlen] at this
      scalar_tac
    step*
    case hout =>
      have hout' : out.val.map (·.bv) = _ := hout
      simp only [vbytes, out1_post, List.map_append, hout', i6_post]
      rw [take_succ _ _ (by scalar_tac), encrypt_getElem! _ _ _ _ _ (by simp [msgBytes, Slice.length] at *; scalar_tac)]
      simp [i3_post, i4_post, hi2, ← hks1, bytes, msgBytes]
      rw [List.getElem?_eq_getElem (show i.val < msg.val.length by scalar_tac),
        List.getElem?_eq_getElem (show i.val % 64 < ks1.val.length by simp; omega)]
      rfl
  · simp only [WP.spec_ok]
    rw [hout, List.take_of_length_le]
    rw [encrypt_length]; simp [msgBytes] at *; scalar_tac
termination_by msg.length - i.val
decreasing_by scalar_decr_tac

@[step] theorem encrypt.spec (key : Array U8 32#usize) (counter : U32) (nonce : Array U8 12#usize)
    (msg : Slice U8) :
    encrypt key counter nonce msg ⦃ r =>
      vbytes r = Chacha20.encrypt (bytes key) counter.bv (bytes nonce) (msgBytes msg) ⦄ := by
  unfold encrypt
  step with encrypt_loop.spec as ⟨ r, hr ⟩
  all_goals first | exact hr | simp

end verissl.chacha20
