import Verissl.Spec.Chacha20
import Verissl.Spec.Poly1305

/-!
# ChaCha20-Poly1305 specification (RFC 8439)

A direct transcription of RFC 8439, sections 2.6 and 2.8, built on `Verissl.Spec.Chacha20` and
`Verissl.Spec.Poly1305`. The 96-bit nonce is the RFC's `constant | iv`. Like the other specs, this
is trusted and independent of the Rust code and of Aeneas.
-/

namespace Spec.Aead

/-- 2.6 `poly1305_key_gen`: the first 32 bytes of ChaCha20 block 0. -/
def poly1305KeyGen (key nonce : List Byte) : List Byte :=
  (Chacha20.block key 0 nonce).take 32

/-- 2.8.1 `pad16`: zero bytes up to the next multiple of 16 (none if already a multiple). -/
def pad16 (x : List Byte) : List Byte :=
  if x.length % 16 = 0 then [] else List.replicate (16 - x.length % 16) 0

/-- `num_to_8_le_bytes`: the low 64 bits of a number as 8 little-endian bytes. -/
def numTo8LeBytes (n : Nat) : List Byte :=
  (List.range 8).map fun i => BitVec.ofNat 8 (n / 256 ^ i)

/-- The Poly1305 input of 2.8.1: aad, padding, ciphertext, padding, then both lengths. -/
def macData (aad ciphertext : List Byte) : List Byte :=
  aad ++ pad16 aad ++ ciphertext ++ pad16 ciphertext ++
    numTo8LeBytes aad.length ++ numTo8LeBytes ciphertext.length

/-- 2.8.1 `chacha20_aead_encrypt`: the ciphertext (block counter from 1) and the tag. -/
def aeadEncrypt (key nonce aad plaintext : List Byte) : List Byte × List Byte :=
  let otk := poly1305KeyGen key nonce
  let ciphertext := Chacha20.encrypt key 1 nonce plaintext
  (ciphertext, Poly1305.mac (macData aad ciphertext) otk)

/-- 2.8 decryption: the tag is recomputed from the received ciphertext; on a match the plaintext
is returned, otherwise nothing. -/
def aeadDecrypt (key nonce aad ciphertext tag : List Byte) : Option (List Byte) :=
  if Poly1305.mac (macData aad ciphertext) (poly1305KeyGen key nonce) = tag then
    some (Chacha20.encrypt key 1 nonce ciphertext)
  else none

end Spec.Aead
