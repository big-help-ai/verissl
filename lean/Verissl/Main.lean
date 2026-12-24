import Verissl.Proofs.Sha256
import Verissl.Proofs.Sha1
import Verissl.Proofs.Md5
import Verissl.Proofs.Sm3
import Verissl.Proofs.Sm4
import Verissl.Proofs.Blake2s
import Verissl.Proofs.Blake2b
import Verissl.Proofs.Keccak
import Verissl.Proofs.Ripemd160
import Verissl.Proofs.Siphash
import Verissl.Proofs.Hmac
import Verissl.Proofs.Hkdf
import Verissl.Proofs.Chacha20
import Verissl.Proofs.Poly1305
import Verissl.Proofs.Aead
import Verissl.Proofs.X25519

/-!
# Main result

The Rust function `verissl::sha256::sha256`, as translated to Lean by Charon and Aeneas, never panics
and never loops forever on any input whose length in bits fits in 64 bits (the limit FIPS 180-4 sets),
and its output is exactly the SHA-256 digest defined in `Verissl.Spec.Sha256`. The same holds for
`verissl::sha256::sha224` against `Spec.Sha224.hash`, for `verissl::sha1::sha1` against
`Spec.Sha1.hash`, for `verissl::md5::md5` against `Spec.Md5.hash`, for `verissl::ripemd160::ripemd160` against
`Spec.Ripemd160.hash`, for `verissl::sm3::sm3` against `Spec.Sm3.hash`, for the SM4 block cipher and SM4-ECB (`verissl::sm4`) against `Spec.Sm4`, for `verissl::blake2s::blake2s` against
`Spec.Blake2s.hash`, for `verissl::blake2b::blake2b` against `Spec.Blake2b.hash`, for `verissl::keccak::keccak` against `Spec.Keccak.sponge`, for `verissl::siphash::siphash` and `siphash128` against `Spec.Siphash`, for
`verissl::hmac::hmac_sha256` against `Verissl.Spec.Hmac`, and for `verissl::hkdf::extract` and
`verissl::hkdf::expand` against `Verissl.Spec.Hkdf`, and for `verissl::chacha20::encrypt` against
`Verissl.Spec.Chacha20`, for `verissl::poly1305::poly1305` against `Verissl.Spec.Poly1305`, and for the ChaCha20-Poly1305 AEAD
(`verissl::aead::seal` and `verissl::aead::open`) against `Verissl.Spec.Aead`, and for
`verissl::x25519::x25519` against `Verissl.Spec.X25519`.
-/

open Aeneas Aeneas.Std Result

namespace verissl

unseal Result in
/-- A total-correctness spec means the computation returns `ok`: `Result` has no effect other than
failure, and failure has no weakest precondition. -/
theorem ok_of_spec {α} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ v, m = ok v ∧ p v :=
  Data.Coinductive.DWP.induction (θ := WP.effectWP) (m := m)
    (P := fun (t : Data.Coinductive.ITree RustEffect α) _ => ∃ v, t = Result.ok v ∧ p v)
    (fun v _ hv => ⟨v, rfl, hv⟩)
    (fun effect _ _ hwp => by
      rcases effect with ⟨e⟩
      exact hwp.elim)
    h

/-- **SHA-256 is correct.** For every byte slice `msg` with `8 · |msg| < 2⁶⁴`, the Rust `sha256`
returns successfully, and the 32 bytes it returns are `Spec.Sha256.hash` of the message. -/
theorem sha256_correct (msg : Slice U8) (h : 8 * msg.length < 2 ^ 64) :
    ∃ out, sha256.sha256 msg = ok out ∧
      out.val.map (·.bv) = Spec.Sha256.hash (msg.val.map (·.bv)) :=
  ok_of_spec (sha256.sha256_spec msg h)

/-- **SHA-224 is correct.** For every byte slice `msg` with `8 · |msg| < 2⁶⁴`, the Rust `sha224`
returns successfully, and the 28 bytes it returns are `Spec.Sha224.hash` of the message. -/
theorem sha224_correct (msg : Slice U8) (h : 8 * msg.length < 2 ^ 64) :
    ∃ out, sha256.sha224 msg = ok out ∧
      out.val.map (·.bv) = Spec.Sha224.hash (msg.val.map (·.bv)) :=
  ok_of_spec (sha256.sha224_spec msg h)

/-- **SHA-1 is correct.** For every byte slice `msg` with `8 · |msg| < 2⁶⁴`, the Rust `sha1`
returns successfully, and the 20 bytes it returns are `Spec.Sha1.hash` of the message. -/
theorem sha1_correct (msg : Slice U8) (h : 8 * msg.length < 2 ^ 64) :
    ∃ out, sha1.sha1 msg = ok out ∧
      out.val.map (·.bv) = Spec.Sha1.hash (msg.val.map (·.bv)) :=
  ok_of_spec (sha1.sha1_spec msg h)

/-- **MD5 is correct.** For every byte slice `msg` with `8 · |msg| < 2⁶⁴`, the Rust `md5` returns
successfully, and the 16 bytes it returns are `Spec.Md5.hash` of the message. -/
theorem md5_correct (msg : Slice U8) (h : 8 * msg.length < 2 ^ 64) :
    ∃ out, md5.md5 msg = ok out ∧
      out.val.map (·.bv) = Spec.Md5.hash (msg.val.map (·.bv)) :=
  ok_of_spec (md5.md5_spec msg h)

/-- **RIPEMD-160 is correct.** For every byte slice `msg` with `8 · |msg| < 2⁶⁴`, the Rust
`ripemd160` returns successfully, and the 20 bytes it returns are `Spec.Ripemd160.hash` of the
message. -/
theorem ripemd160_correct (msg : Slice U8) (h : 8 * msg.length < 2 ^ 64) :
    ∃ out, ripemd160.ripemd160 msg = ok out ∧
      out.val.map (·.bv) = Spec.Ripemd160.hash (msg.val.map (·.bv)) :=
  ok_of_spec (ripemd160.ripemd160_spec msg h)

/-- **SM3 is correct.** For every byte slice `msg` with `8 · |msg| < 2⁶⁴`, the Rust `sm3` returns
successfully, and the 32 bytes it returns are `Spec.Sm3.hash` of the message. -/
theorem sm3_correct (msg : Slice U8) (h : 8 * msg.length < 2 ^ 64) :
    ∃ out, sm3.sm3 msg = ok out ∧
      out.val.map (·.bv) = Spec.Sm3.hash (msg.val.map (·.bv)) :=
  ok_of_spec (sm3.sm3_spec msg h)

/-- **SM4 is correct**: for every 16-byte key and block, the Rust `encrypt_block` and
`decrypt_block` return successfully with exactly `Spec.Sm4.encrypt` and `Spec.Sm4.decrypt`. -/
theorem sm4_encrypt_block_correct (key block : Array U8 16#usize) :
    ∃ out, sm4.encrypt_block key block = ok out ∧
      out.val.map (·.bv) = Spec.Sm4.encrypt (key.val.map (·.bv)) (block.val.map (·.bv)) :=
  ok_of_spec (sm4.encrypt_block_spec key block)

theorem sm4_decrypt_block_correct (key block : Array U8 16#usize) :
    ∃ out, sm4.decrypt_block key block = ok out ∧
      out.val.map (·.bv) = Spec.Sm4.decrypt (key.val.map (·.bv)) (block.val.map (·.bv)) :=
  ok_of_spec (sm4.decrypt_block_spec key block)

/-- **SM4-ECB is correct**: for every 16-byte key and message, `ecb_encrypt` and `ecb_decrypt`
return successfully with exactly `Spec.Sm4.ecbEncrypt` and `Spec.Sm4.ecbDecrypt` (each whole
16-byte block on its own; a partial last block is ignored). -/
theorem sm4_ecb_encrypt_correct (key : Array U8 16#usize) (data : Slice U8) :
    ∃ out, sm4.ecb_encrypt key data = ok out ∧
      out.val.map (·.bv) = Spec.Sm4.ecbEncrypt (key.val.map (·.bv)) (data.val.map (·.bv)) :=
  ok_of_spec (sm4.ecb_encrypt_spec key data)

theorem sm4_ecb_decrypt_correct (key : Array U8 16#usize) (data : Slice U8) :
    ∃ out, sm4.ecb_decrypt key data = ok out ∧
      out.val.map (·.bv) = Spec.Sm4.ecbDecrypt (key.val.map (·.bv)) (data.val.map (·.bv)) :=
  ok_of_spec (sm4.ecb_decrypt_spec key data)

/-- **BLAKE2s is correct**, keyed or not. For every key of at most 64 bytes (RFC 7693 allows up to
32), 8-byte salt and personalization, output length of at most 32 bytes and message, the Rust
`blake2s` returns successfully with exactly `Spec.Blake2s.hash`, provided the key block plus the
message fits in a `Vec` and its length in bytes fits in 64 bits. -/
theorem blake2s_correct (key : Slice U8) (salt personal : Array U8 8#usize) (nn : Usize) (msg : Slice U8)
    (hk : key.length ≤ 64) (hnn : nn.val ≤ 32) (hmsg : msg.length + 128 ≤ Usize.max)
    (h64 : msg.length + 128 < 2 ^ 64) :
    ∃ out, blake2s.blake2s key salt personal nn msg = ok out ∧
      out.val.map (·.bv) = Spec.Blake2s.hash (key.val.map (·.bv)) (salt.val.map (·.bv))
        (personal.val.map (·.bv)) nn.val (msg.val.map (·.bv)) :=
  ok_of_spec (blake2s.blake2s_spec key salt personal nn msg hk hnn hmsg h64)

/-- **BLAKE2b is correct**, keyed or not. For every key of at most 128 bytes (RFC 7693 allows up to
64), 16-byte salt and personalization, output length of at most 64 bytes and message, the Rust
`blake2b` returns successfully with exactly `Spec.Blake2b.hash`, provided the key block plus the
message fits in a `Vec` and its length in bytes fits in 64 bits. -/
theorem blake2b_correct (key : Slice U8) (salt personal : Array U8 16#usize) (nn : Usize) (msg : Slice U8)
    (hk : key.length ≤ 128) (hnn : nn.val ≤ 64) (hmsg : msg.length + 256 ≤ Usize.max)
    (h64 : msg.length + 256 < 2 ^ 64) :
    ∃ out, blake2b.blake2b key salt personal nn msg = ok out ∧
      out.val.map (·.bv) = Spec.Blake2b.hash (key.val.map (·.bv)) (salt.val.map (·.bv))
        (personal.val.map (·.bv)) nn.val (msg.val.map (·.bv)) :=
  ok_of_spec (blake2b.blake2b_spec key salt personal nn msg hk hnn hmsg h64)

/-- **The Keccak sponge is correct**: for every rate that is a multiple of 8 bytes up to 200, every
domain byte, message and output length, the Rust `keccak` returns successfully with exactly
`Spec.Keccak.sponge`. SHA3-224/256/384/512 (`Spec.Keccak.sha3_256` and so on), SHAKE128/256, the
original Keccak and OpenSSL's KECCAK-KMAC digests are all this sponge with a fixed rate and
domain byte. -/
theorem keccak_correct (rate : Usize) (ds : U8) (msg : Slice U8) (outlen : Usize)
    (hr8 : rate.val % 8 = 0) (hr : rate.val ≤ 200) (hr0 : 0 < rate.val) (hmax : outlen.val ≤ Usize.max) :
    ∃ out, keccak.keccak rate ds msg outlen = ok out ∧
      out.val.map (·.bv) = Spec.Keccak.sponge rate.val ds.bv (msg.val.map (·.bv)) outlen.val :=
  ok_of_spec (keccak.keccak_spec rate ds msg outlen hr8 hr hr0 hmax)

/-- **SipHash is correct.** For every 16-byte key, message and pair of round counts `c`, `d`, the
Rust `siphash` returns successfully with exactly `Spec.Siphash.mac c d key msg` (8-byte tag). -/
theorem siphash_correct (key : Array U8 16#usize) (msg : Slice U8) (c d : Usize) :
    ∃ out, siphash.siphash key msg c d = ok out ∧
      out.val.map (·.bv) = Spec.Siphash.mac c.val d.val (key.val.map (·.bv)) (msg.val.map (·.bv)) :=
  ok_of_spec (siphash.siphash_spec key msg c d)

/-- **SipHash with a 16-byte tag is correct**, for every key, message and round counts. -/
theorem siphash128_correct (key : Array U8 16#usize) (msg : Slice U8) (c d : Usize) :
    ∃ out, siphash.siphash128 key msg c d = ok out ∧
      out.val.map (·.bv) = Spec.Siphash.mac128 c.val d.val (key.val.map (·.bv)) (msg.val.map (·.bv)) :=
  ok_of_spec (siphash.siphash128_spec key msg c d)

/-- **HMAC-SHA256 is correct.** For every key and message, the Rust `hmac_sha256` returns
successfully with exactly `Spec.Hmac.hmac key msg`, provided both SHA-256 inputs stay within
the FIPS 180-4 length limit (the key, and the message plus one 64-byte block) and the inner input
(the message plus 64 bytes) fits in a `Vec` (at most `usize::MAX` bytes). -/
theorem hmac_sha256_correct (key msg : Slice U8) (hkey : 8 * key.length < 2 ^ 64)
    (hmsg : 8 * (msg.length + 64) < 2 ^ 64) (hvec : msg.length + 64 ≤ Usize.max) :
    ∃ out, hmac.hmac_sha256 key msg = ok out ∧
      out.val.map (·.bv) = Spec.Hmac.hmac (key.val.map (·.bv)) (msg.val.map (·.bv)) :=
  ok_of_spec (hmac.hmac_sha256_spec key msg hkey hmsg hvec)

/-- **HKDF-Extract is correct**, under the same conditions as HMAC (the salt is the HMAC key and
the input key material the message). -/
theorem hkdf_extract_correct (salt ikm : Slice U8) (hsalt : 8 * salt.length < 2 ^ 64)
    (hikm : 8 * (ikm.length + 64) < 2 ^ 64) (hvec : ikm.length + 64 ≤ Usize.max) :
    ∃ out, hkdf.extract salt ikm = ok out ∧
      out.val.map (·.bv) = Spec.Hkdf.extract (salt.val.map (·.bv)) (ikm.val.map (·.bv)) :=
  ok_of_spec (hkdf.extract_spec salt ikm hsalt hikm hvec)

/-- **HKDF-Expand is correct.** For every output length L ≤ 255 · 32 (the RFC's limit; the Rust
panics above it), `expand` returns exactly `Spec.Hkdf.expand prk info L`. Each HMAC input is at
most T(i-1) ‖ info ‖ i, so `info` is bounded as the HMAC message is, plus those 33 bytes. -/
theorem hkdf_expand_correct (prk info : Slice U8) (len : Usize) (hlen : len.val ≤ 255 * 32)
    (hprk : 8 * prk.length < 2 ^ 64)
    (hinfo : 8 * (info.length + 97) < 2 ^ 64) (hvec : info.length + 97 ≤ Usize.max) :
    ∃ out, hkdf.expand prk info len = ok out ∧
      out.val.map (·.bv) = Spec.Hkdf.expand (prk.val.map (·.bv)) (info.val.map (·.bv)) len.val :=
  ok_of_spec (hkdf.expand_spec prk info len hlen hprk hinfo hvec)

/-- **ChaCha20 is correct.** For every key, nonce, initial block counter and message (of any
length), the Rust `encrypt` returns exactly `Spec.Chacha20.encrypt`. Decryption is the same
function. -/
theorem chacha20_correct (key : Array U8 32#usize) (counter : U32) (nonce : Array U8 12#usize)
    (msg : Slice U8) :
    ∃ out, chacha20.encrypt key counter nonce msg = ok out ∧
      out.val.map (·.bv) = Spec.Chacha20.encrypt (key.val.map (·.bv)) counter.bv
        (nonce.val.map (·.bv)) (msg.val.map (·.bv)) :=
  ok_of_spec (chacha20.encrypt.spec key counter nonce msg)

/-- **Poly1305 is correct.** For every key and message (of any length), the Rust `poly1305`
returns exactly `Spec.Poly1305.mac msg key`: the arithmetic modulo 2¹³⁰ − 5 in 26-bit limbs never
overflows and always reduces to the spec's value. -/
theorem poly1305_correct (key : Array U8 32#usize) (msg : Slice U8) :
    ∃ out, poly1305.poly1305 key msg = ok out ∧
      out.val.map (·.bv) = Spec.Poly1305.mac (msg.val.map (·.bv)) (key.val.map (·.bv)) :=
  ok_of_spec (poly1305.poly1305.spec key msg)

/-- **ChaCha20-Poly1305 encryption is correct.** For every key, nonce, additional data and
plaintext whose total length leaves room for the Poly1305 input in a `Vec`, `seal` returns exactly
the ciphertext and tag of `Spec.Aead.aeadEncrypt`. -/
theorem aead_seal_correct (key : Array U8 32#usize) (nonce : Array U8 12#usize) (aad pt : Slice U8)
    (h : aad.length + pt.length + 46 ≤ Usize.max) :
    ∃ ct tag, aead.seal key nonce aad pt = ok (ct, tag) ∧
      (ct.val.map (·.bv), tag.val.map (·.bv)) = Spec.Aead.aeadEncrypt (key.val.map (·.bv))
        (nonce.val.map (·.bv)) (aad.val.map (·.bv)) (pt.val.map (·.bv)) := by
  obtain ⟨⟨ct, tag⟩, he, hp⟩ := ok_of_spec (aead.«seal».spec key nonce aad pt h)
  exact ⟨ct, tag, he, hp⟩

/-- **ChaCha20-Poly1305 decryption is correct.** `open` returns the plaintext exactly when
`Spec.Aead.aeadDecrypt` does (the recomputed tag matches), and nothing otherwise. -/
theorem aead_open_correct (key : Array U8 32#usize) (nonce : Array U8 12#usize) (aad ct : Slice U8)
    (tag : Array U8 16#usize) (h : aad.length + ct.length + 46 ≤ Usize.max) :
    ∃ out, aead.open key nonce aad ct tag = ok out ∧
      out.map (·.val.map (·.bv)) = Spec.Aead.aeadDecrypt (key.val.map (·.bv)) (nonce.val.map (·.bv))
        (aad.val.map (·.bv)) (ct.val.map (·.bv)) (tag.val.map (·.bv)) :=
  ok_of_spec (aead.«open».spec key nonce aad ct tag h)

/-- **X25519 is correct.** For every 32-byte scalar and u-coordinate, the Rust `x25519` returns
exactly `Spec.X25519.x25519 k u` (RFC 7748): the clamped scalar, the Montgomery ladder over its
bits with constant-time swaps, inversion by exponentiation, and the canonical encoding. -/
theorem x25519_correct (k u : Array U8 32#usize) :
    ∃ out, x25519.x25519 k u = ok out ∧
      out.val.map (·.bv) = Spec.X25519.x25519 (k.val.map (·.bv)) (u.val.map (·.bv)) :=
  ok_of_spec (x25519.x25519.spec k u)

end verissl
