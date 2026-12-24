import Verissl.Main

/-!
Fails the build unless the main theorems rest only on Lean's three standard axioms. `sorryAx`
(an unfinished proof) or a `_native` / `Lean.ofReduceBool` axiom (a proof checked by compiled
code rather than the kernel, as `bv_decide` and `native_decide` produce) would change this output.
-/

/-- info: 'verissl.sha256_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.sha256_correct

/-- info: 'verissl.sha224_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.sha224_correct

/-- info: 'verissl.sha1_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.sha1_correct

/-- info: 'verissl.md5_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.md5_correct

/-- info: 'verissl.ripemd160_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.ripemd160_correct

/-- info: 'verissl.sm3_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.sm3_correct

/-- info: 'verissl.sm4_encrypt_block_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.sm4_encrypt_block_correct

/-- info: 'verissl.sm4_decrypt_block_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.sm4_decrypt_block_correct

/-- info: 'verissl.sm4_ecb_encrypt_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.sm4_ecb_encrypt_correct

/-- info: 'verissl.sm4_ecb_decrypt_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.sm4_ecb_decrypt_correct

/-- info: 'verissl.blake2s_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.blake2s_correct

/-- info: 'verissl.blake2b_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.blake2b_correct

/-- info: 'verissl.keccak_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.keccak_correct

/-- info: 'verissl.siphash_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.siphash_correct

/-- info: 'verissl.siphash128_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.siphash128_correct

/-- info: 'verissl.hmac_sha256_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.hmac_sha256_correct

/-- info: 'verissl.hkdf_extract_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.hkdf_extract_correct

/-- info: 'verissl.hkdf_expand_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.hkdf_expand_correct

/-- info: 'verissl.chacha20_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.chacha20_correct

/-- info: 'verissl.poly1305_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.poly1305_correct

/-- info: 'verissl.aead_seal_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.aead_seal_correct

/-- info: 'verissl.aead_open_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.aead_open_correct

/-- info: 'verissl.x25519_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verissl.x25519_correct
