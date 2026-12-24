# verissl

[![check](https://github.com/big-help-ai/verissl/actions/workflows/check.yml/badge.svg)](https://github.com/big-help-ai/verissl/actions/workflows/check.yml)

![OpenSSL verified: progress bar](docs/progress.svg)

The bar counts OpenSSL's algorithm entries (digests, ciphers, MACs, KDFs, key exchange, signatures, KEMs from OpenSSL 3.6's providers, listed in `docs/openssl-algorithms.txt`) and how many of them are proven end to end here. It is a rough measure: an entry counts only when all of it is proven (HMAC and HKDF are proven for SHA-256 only, so OpenSSL's generic HMAC and HKDF entries do not count), and it leaves out everything that is not an algorithm, such as TLS itself, X.509 and ASN.1 parsing. `scripts/progress.py` draws it, and the meter on the [project site](https://big-help-ai.github.io/verissl/), from `lean/Verissl/Audit.lean`, and `scripts/check.sh` fails when either is out of date.

An ongoing effort to build OpenSSL-style cryptography in Rust that is **proven correct in Lean 4**. It began at Sundai Club's Hack 154 at MIT on December 13, 2026; the [project site](https://big-help-ai.github.io/verissl/) has the roadmap, and the [issues](https://github.com/big-help-ai/verissl/issues) are open for contributors. The Rust source is translated to Lean by [Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas), and the translation is proven equal to a specification transcribed from the standard.

Proven so far: the cryptographic core of the TLS 1.3 suite X25519 + ChaCha20-Poly1305 + SHA-256, each proven end to end: **SHA-256** (FIPS 180-4), **HMAC-SHA256** (FIPS 198-1, RFC 2104), **HKDF-SHA256** (RFC 5869), **ChaCha20**, **Poly1305** and the **ChaCha20-Poly1305 AEAD** (RFC 8439), and **X25519** (RFC 7748). Also proven: **SHA-224** (FIPS 180-4), which shares SHA-256's code with a different initial value, **SM3** (GB/T 32905-2016, the Chinese national hash standard), the **SM4** block cipher (GB/T 32907-2016) and SM4-ECB, **BLAKE2s** (RFC 7693, keyed and unkeyed, with salt and personalization, so both OpenSSL's BLAKE2S-256 digest and its BLAKE2SMAC), **BLAKE2b** (RFC 7693, the 64-bit variant, likewise both BLAKE2B-512 and BLAKE2BMAC), the **Keccak sponge** (FIPS 202: SHA3-224/256/384/512, SHAKE128/256, the original Keccak and OpenSSL's KECCAK-KMAC digests, twelve OpenSSL entries from one proof), **RIPEMD-160** (Dobbertin, Bosselaers and Preneel, 1996), **SHA-1** (FIPS 180-4) and **MD5** (RFC 1321), the last two legacy and no longer collision resistant, which share SHA-256's padding, and **SipHash** (Aumasson and Bernstein, 2012) with any round counts and an 8- or 16-byte tag, as OpenSSL's SIPHASH MAC offers. TLS itself (the handshake, key schedule, records and certificates) is not proven yet; see "Not done".

## What is proven

`lean/Verissl/Main.lean`:

```lean
theorem sha256_correct (msg : Slice U8) (h : 8 * msg.length < 2 ^ 64) :
    ∃ out, sha256.sha256 msg = ok out ∧
      out.val.map (·.bv) = Spec.Sha256.hash (msg.val.map (·.bv))
```

For every message whose length in bits fits in 64 bits (FIPS 180-4's own limit), the Rust function `verissl::sha256::sha256`:

- returns, with no panic (no overflow, no out-of-bounds index) and no infinite loop, and
- returns exactly the digest that `Spec.Sha256.hash` defines.

`sha224_correct` says the same for `verissl::sha256::sha224` against `Spec.Sha224.hash`. Both functions run the same `finish` (padding and compression) from their own initial value, and its proof covers any initial value. `sha1_correct` says the same for `verissl::sha1::sha1` against `Spec.Sha1.hash`. `keccak_correct` covers the Keccak sponge for every rate that is a multiple of 8 bytes up to 200, every domain byte, message and output length; the round constants and ρ offsets in its spec are computed by FIPS 202's own algorithms. `blake2s_correct` covers BLAKE2s for every key of up to 64 bytes (the RFC allows 32), salt, personalization and output length up to 32 bytes; the key block plus the message must fit in a `Vec`. `blake2b_correct` does the same for BLAKE2b with keys up to 128 bytes (the RFC allows 64), 16-byte salt and personalization and output up to 64 bytes. `ripemd160_correct`, `md5_correct` and `sm3_correct` say the same for `verissl::md5::md5` and `verissl::sm3::sm3` against `Spec.Md5.hash` and `Spec.Sm3.hash`. `sm4_encrypt_block_correct` and `sm4_decrypt_block_correct` cover one SM4 block for every key, and `sm4_ecb_encrypt_correct` and `sm4_ecb_decrypt_correct` cover ECB over every whole 16-byte block of any message (OpenSSL's SM4-ECB with padding off). MD5, SHA-1, SM3 and SHA-256 build their last one or two blocks with the shared `verissl::md::tail`, proven once in `Proofs/Md.lean`; MD5 passes it the length little-endian, the SHA functions big-endian.

`siphash_correct` and `siphash128_correct` do the same for `verissl::siphash::siphash` and `siphash128` against `Spec.Siphash.mac` and `mac128`, for every 16-byte key, message and pair of round counts c and d (SipHash-2-4 is c = 2, d = 4; OpenSSL reads 0 as its default). There are no conditions. The 16-byte tag is not in the paper, so its spec follows the authors' reference implementation, which is also what OpenSSL computes.

```lean
theorem hmac_sha256_correct (key msg : Slice U8) (hkey : 8 * key.length < 2 ^ 64)
    (hmsg : 8 * (msg.length + 64) < 2 ^ 64) (hvec : msg.length + 64 ≤ Usize.max) :
    ∃ out, hmac.hmac_sha256 key msg = ok out ∧
      out.val.map (·.bv) = Spec.Hmac.hmac (key.val.map (·.bv)) (msg.val.map (·.bv))
```

The same for `verissl::hmac::hmac_sha256` against `Spec.Hmac.hmac`, for any key length (keys longer than 64 bytes are hashed first). The proof reuses the SHA-256 theorem for both hash calls, so it only has to show that the Rust builds the right key block and the right hash inputs. The conditions keep both SHA-256 inputs under FIPS 180-4's length limit, and keep the inner input (message plus 64 bytes) within `usize::MAX`, since Aeneas's model of `Vec::push` fails beyond that.

`hkdf_extract_correct` and `hkdf_expand_correct` do the same for `verissl::hkdf` against `Spec.Hkdf`, for every output length up to the RFC's 255 · 32 bytes (the Rust panics above it). The proofs reuse the HMAC theorem for every block.

`chacha20_correct` does the same for `verissl::chacha20::encrypt` against `Spec.Chacha20.encrypt`, for every key, nonce, initial block counter and message length (the block counter wraps modulo 2³², as a 32-bit counter does). There are no conditions.

`poly1305_correct` does the same for `verissl::poly1305::poly1305` against `Spec.Poly1305.mac`, for every key and message length, with no conditions. This is the first proof about arithmetic modulo a prime: the Rust keeps the accumulator in five 26-bit limbs (the "donna" layout) and the proof shows that the limb products never overflow 64 bits, that folding 2¹³⁰ back in as 5 is exact modulo 2¹³⁰ − 5, and that the final constant-time selection of h or h − p gives h mod p.

`aead_seal_correct` and `aead_open_correct` do the same for the ChaCha20-Poly1305 AEAD (`verissl::aead::seal` and `open`) against `Spec.Aead`: the one-time Poly1305 key from block 0, encryption from block 1, the padded Poly1305 input with both lengths, and decryption that returns the plaintext exactly when the recomputed tag matches (compared without branching on the tag bytes). The one condition is that the additional data and message together leave room for the Poly1305 input in a `Vec`.

`x25519_correct` does the same for `verissl::x25519::x25519` against `Spec.X25519.x25519` (RFC 7748), for every scalar and u-coordinate, with no conditions. Field elements are five 51-bit limbs with 128-bit products and 2²⁵⁵ folded back as 19; the proof covers the field operations and their limb bounds, the canonical reduction and encoding, decoding with bit 255 ignored, scalar clamping and bit extraction, inversion as z^(p−2) by square-and-multiply (the exponent's bit table is checked by the Lean kernel), and the 255-step Montgomery ladder with its mask-based conditional swap. Working out the encoding proof exposed a bug in a first draft of the reduction (it could leave a limb at exactly 2⁵¹ and then mis-encode rare values); the committed code reduces to canonical limbs instead.

The build checks that every theorem uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`): no `sorry`, and no proof checked by compiled code instead of the kernel (`bv_decide`, `native_decide`). See `lean/Verissl/Audit.lean`.

## What you have to trust

- **The specs** in `lean/Verissl/Spec/`: `Sha256.lean` (84 lines), `Hmac.lean` (32), `Hkdf.lean` (31), `Chacha20.lean` (65), `Poly1305.lean` (39), `Aead.lean` (44), `X25519.lean` (76) and `Bytes.lean`. They are written to be read side by side with FIPS 180-4, FIPS 198-1, RFC 5869, RFC 8439 and RFC 7748 and are independent of the Rust code. `lean/Verissl/SpecTests/` checks them against the FIPS/NIST, RFC 4231, RFC 5869, RFC 8439 and RFC 7748 test vectors, the 55/56/64-byte padding boundaries and a 64-byte HMAC key, so a typo in a spec would show up there.
- **Charon and Aeneas**: that the generated `lean/Verissl/Extracted/Funs.lean` means what the Rust means, including Aeneas's Lean models of `u32` arithmetic, rotations, casts, arrays, slices and `Vec`.
- **rustc**, which compiles the same source to machine code.
- **The Lean kernel.**

## Layout

| Path | What it is |
| --- | --- |
| `src/sha256.rs`, `src/sha1.rs`, `src/md5.rs`, `src/ripemd160.rs`, `src/sm3.rs`, `src/sm4.rs`, `src/blake2s.rs`, `src/blake2b.rs`, `src/keccak.rs`, `src/md.rs`, `src/siphash.rs`, `src/hmac.rs`, `src/hkdf.rs`, `src/chacha20.rs`, `src/poly1305.rs`, `src/aead.rs`, `src/x25519.rs`, `src/bytes.rs` | The Rust implementation, written for Aeneas: `while` loops, fixed-size arrays, wrapping arithmetic |
| `tests/vectors.rs` | SHA-256 and SHA-224: FIPS test vectors, and the padding boundaries checked against `shasum` |
| `tests/sha1_vectors.rs` | SHA-1: FIPS test vectors and the padding boundaries |
| `tests/ripemd160_vectors.rs` | RIPEMD-160: the paper's vectors and the padding boundaries |
| `tests/md5_vectors.rs` | MD5: the RFC 1321 test suite and the padding boundaries |
| `tests/keccak_vectors.rs` | SHA-3 and SHAKE against FIPS 202 examples and Python's hashlib, the original Keccak and KECCAK-KMAC against `openssl dgst` |
| `tests/blake2s_vectors.rs` | BLAKE2s: RFC 7693, keys, salts, personalizations and output lengths against Python's hashlib, and BLAKE2SMAC against `openssl mac` |
| `tests/blake2b_vectors.rs` | BLAKE2b: RFC 7693, keys, salts, personalizations and output lengths against Python's hashlib, and BLAKE2BMAC against `openssl mac` |
| `tests/sm3_vectors.rs` | SM3: the standard's examples, the padding boundaries and a million bytes, checked against `openssl dgst -sm3` |
| `tests/sm4_vectors.rs` | SM4: the standard's two examples (one of them a million encryptions) and ECB in both directions against `openssl enc -sm4-ecb` |
| `tests/siphash_vectors.rs` | SipHash: the reference vectors, and lengths 0 to 39 with several round counts and both tag sizes checked against `openssl mac` |
| `tests/hmac_vectors.rs` | HMAC-SHA256: RFC 4231 vectors, and key lengths 0/63/64/65 checked against `openssl` |
| `tests/hkdf_vectors.rs` | HKDF-SHA256: RFC 5869 vectors, and output lengths up to the maximum checked against `openssl kdf` |
| `tests/chacha20_vectors.rs` | ChaCha20: RFC 8439 vectors, and message lengths around block boundaries checked against `openssl enc -chacha20` |
| `tests/poly1305_vectors.rs` | Poly1305: the RFC 8439 vector, and keys and messages around block boundaries checked against `openssl mac Poly1305` |
| `tests/aead_vectors.rs` | ChaCha20-Poly1305: the RFC 8439 vector, round trips around the padding, and rejection of changed tags and ciphertexts |
| `tests/x25519_vectors.rs` | X25519: the RFC 7748 vectors and iterated test (1 and 1000 rounds), and an all-0xff case from the `cryptography` Python package |
| `lean/Verissl/Extracted/` | Lean generated from the Rust by `scripts/extract.sh` (committed, never edited by hand) |
| `lean/Verissl/Spec/` | The specification |
| `lean/Verissl/SpecTests/` | Test vectors run against the specification at build time |
| `lean/Verissl/Proofs/Sha256Core.lean` | One block: Σ/σ/Ch/Maj, word reads, the round, the message schedule, `compress` |
| `lean/Verissl/Proofs/Md.lean` | Padding shared by MD5, SHA-1 and SHA-256: block loading and the last one or two blocks (`tail`) |
| `lean/Verissl/Proofs/Sha256.lean` | Whole messages for SHA-256 and SHA-224: the absorb loop, `finish`, digest output |
| `lean/Verissl/Proofs/Sha1.lean` | SHA-1: the block function and whole messages |
| `lean/Verissl/Proofs/Ripemd160.lean` | RIPEMD-160: the two lines of 80 steps, the combination and whole messages |
| `lean/Verissl/Proofs/Md5.lean` | MD5: the 64 steps, the block function and whole messages |
| `lean/Verissl/Proofs/Keccak.lean` | Keccak-f[1600] (θ, ρ, π, χ, ι), absorbing, padding and squeezing |
| `lean/Verissl/Proofs/Blake2s.lean` | BLAKE2s: G, the permuted rounds, F, the parameter block, the data blocks and the output |
| `lean/Verissl/Proofs/Blake2b.lean` | BLAKE2b: the same structure on 64-bit words, 12 rounds and 128-byte blocks |
| `lean/Verissl/Proofs/Sm3.lean` | SM3: message expansion, the 64 rounds and whole messages |
| `lean/Verissl/Proofs/Sm4.lean` | SM4: τ and the S-box, the rounds and key schedule as folds over a four-word window, one block, and ECB |
| `lean/Verissl/Proofs/Siphash.lean` | SipHash: SipRound, any number of rounds, the message words and both tag sizes |
| `lean/Verissl/Proofs/Bytes.lean` | Appending a slice (or a prefix of one) to a `Vec<u8>` |
| `lean/Verissl/Proofs/Hmac.lean` | HMAC: the key block K₀, the (K₀ ⊕ pad) ‖ text inputs, the two hash calls |
| `lean/Verissl/Proofs/Hkdf.lean` | HKDF: the chain of blocks T(1), T(2), … and the cut to L bytes |
| `lean/Verissl/Proofs/Chacha20Block.lean` | ChaCha20 block function: quarter round, double round, initial state, serialization |
| `lean/Verissl/Proofs/Chacha20.lean` | ChaCha20 encryption: the byte-at-a-time Rust loop against the spec's block-at-a-time definition |
| `lean/Verissl/Proofs/Poly1305Arith.lean` | Poly1305 limb arithmetic: multiplication modulo p, carries, the final reduction |
| `lean/Verissl/Proofs/Poly1305.lean` | Poly1305: loading little-endian numbers, the block loop, the tag |
| `lean/Verissl/Proofs/Aead.lean` | ChaCha20-Poly1305: the one-time key, the padded Poly1305 input, the tag comparison, seal and open |
| `lean/Verissl/Proofs/X25519Field.lean` | X25519 field arithmetic: add, sub, mul, carries, canonical reduction, conditional swap |
| `lean/Verissl/Proofs/X25519Codec.lean` | X25519 decoding, encoding and inversion |
| `lean/Verissl/Proofs/X25519.lean` | X25519: clamping, scalar bits, the ladder step and loop, the top-level function |
| `lean/Verissl/Main.lean` | The headline theorems |
| `lean/Verissl/Audit.lean` | Fails the build if a theorem picks up `sorry` or extra axioms |
| `capi/` | The C library and its tests (see "Using it from C") |

## Running it

Needs `gh`, `rustup`, and `elan` (the Lean toolchain manager).

```sh
scripts/install-toolchain.sh   # pinned Aeneas release (bundles Charon) + the Rust nightly Charon needs
cd lean && lake exe cache get  # prebuilt Mathlib; Aeneas's prebuilt library is fetched automatically
cd .. && scripts/check.sh      # cargo test, re-extract (must match the commit), build all proofs
```

The toolchain pins live in `scripts/toolchain.env` and `lean/lakefile.lean` and must move together. `scripts/check.sh` takes about half a minute when the proofs are already built; rebuilding the proofs from scratch takes a few minutes.

Changing the Rust breaks the proofs: turning `rotate_right(13)` into `rotate_right(12)` in `big_sigma0` makes the build fail at `big_sigma0.spec`, and hashing keys of exactly 64 bytes (`key.len() >= B` instead of `>`) makes it fail at `key_block.spec`. In ChaCha20, a rotation of 11 instead of 12 fails `quarter_round.spec`, and an off-by-one block counter fails the encryption proof. In Poly1305, folding 2¹³⁰ back in as 4 instead of 5 fails `mul.spec`. In the AEAD, swapping the two length fields of the Poly1305 input fails `mac_data.spec`. In X25519, a24 = 121666 instead of 121665 fails `ladder_step.spec`.

## Using it from C

`capi/` builds `libverissl.a` and `libverissl.dylib` (or `.so`) with `cargo build --release` in that folder. `capi/include/verissl.h` declares `verissl_sha256`, `verissl_sha224`, `verissl_sha1`, `verissl_md5`, `verissl_ripemd160`, `verissl_sm3`, `verissl_sm4_ecb_encrypt`/`_decrypt`, `verissl_blake2s`, `verissl_blake2b`, `verissl_keccak`, `verissl_sha3_224`/`_256`/`_384`/`_512`, `verissl_shake128`/`_256`, `verissl_siphash`, `verissl_siphash128`, `verissl_hmac_sha256`, `verissl_hkdf_sha256_extract`/`_expand`, `verissl_chacha20`, `verissl_poly1305`, `verissl_chacha20_poly1305_seal`/`_open` and `verissl_x25519`.

With the default `compat` feature it also exports the same functions under the names other libraries use, so existing C code can link against verissl without changes:

- OpenSSL: `SHA256`, `SHA224`, `SHA1`, `MD5`, `RIPEMD160`, `HMAC` and `EVP_sha256` (only SHA-256 is accepted as the digest).
- BoringSSL: `X25519`, `X25519_public_from_private`, `SIPHASH_24`, `CRYPTO_chacha_20`, `HKDF`, `HKDF_extract` and `HKDF_expand`.

`capi/test.sh` (part of `scripts/check.sh`) runs the RFC vectors through the C API. It also builds `capi/tests/openssl_dropin.c`, a program written only against OpenSSL's headers, twice: once linked to OpenSSL's libcrypto and once linked to verissl alone. It checks that the two builds print the same digests and MACs. Build without `compat` (`--no-default-features`) to link verissl next to a real libcrypto in one program.

This is the easy part of drop-in compatibility. OpenSSL's main interfaces (`EVP_DigestInit`/`Update`/`Final`, `EVP_EncryptUpdate`, `EVP_PKEY`, `SSL_CTX` and the rest) are not provided, so most programs that use OpenSSL cannot switch yet. The C glue in `capi/` only converts pointers and calls the proven Rust functions, and it is not itself proven.

## Not done

TLS itself (handshake state machine, key schedule, record layer, certificate parsing), streaming (update/finish) APIs, AES, other curves and signatures, OpenSSL's EVP and SSL interfaces, performance work, and any claim about side channels. The code avoids secret-dependent branches in the AEAD tag check, the Poly1305 reduction and the X25519 ladder and reduction, but constant-time execution is not proven.

## License

MIT. See [LICENSE](LICENSE).
