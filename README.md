# verissl

A proof of concept for OpenSSL-style cryptography written in Rust and **proven correct in Lean 4**. The Rust source is translated to Lean by [Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas), and the translation is proven equal to a specification transcribed from the standard.

Scope so far: **SHA-256** (FIPS 180-4), end to end.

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

The build checks that this theorem uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`): no `sorry`, and no proof checked by compiled code instead of the kernel (`bv_decide`, `native_decide`). See `lean/Verissl/Audit.lean`.

## What you have to trust

- **The spec**, `lean/Verissl/Spec/Sha256.lean` (84 lines) and `lean/Verissl/Spec/Bytes.lean`. It is written to be read side by side with FIPS 180-4 and is independent of the Rust code. `lean/Verissl/SpecTests/Sha256.lean` checks it against the FIPS/NIST test vectors and the 55/56/64-byte padding boundaries, so a typo in the spec would show up there.
- **Charon and Aeneas**: that the generated `lean/Verissl/Extracted/Funs.lean` means what the Rust means, including Aeneas's Lean models of `u32` arithmetic, rotations, casts, arrays and slices.
- **rustc**, which compiles the same source to machine code.
- **The Lean kernel.**

## Layout

| Path | What it is |
| --- | --- |
| `src/sha256.rs` | The Rust implementation, written for Aeneas: `while` loops, fixed-size arrays, wrapping arithmetic |
| `tests/vectors.rs` | FIPS test vectors, and the padding boundaries checked against `shasum` |
| `lean/Verissl/Extracted/` | Lean generated from the Rust by `scripts/extract.sh` (committed, never edited by hand) |
| `lean/Verissl/Spec/` | The specification |
| `lean/Verissl/SpecTests/` | Test vectors run against the specification at build time |
| `lean/Verissl/Proofs/Sha256Core.lean` | One block: Σ/σ/Ch/Maj, word reads, the round, the message schedule, `compress` |
| `lean/Verissl/Proofs/Sha256.lean` | Whole messages: block loading, the absorb loop, padding, digest output |
| `lean/Verissl/Main.lean` | The headline theorem |
| `lean/Verissl/Audit.lean` | Fails the build if the theorem picks up `sorry` or extra axioms |

## Running it

Needs `gh`, `rustup`, and `elan` (the Lean toolchain manager).

```sh
scripts/install-toolchain.sh   # pinned Aeneas release (bundles Charon) + the Rust nightly Charon needs
cd lean && lake exe cache get  # prebuilt Mathlib; Aeneas's prebuilt library is fetched automatically
cd .. && scripts/check.sh      # cargo test, re-extract (must match the commit), build all proofs
```

The toolchain pins live in `scripts/toolchain.env` and `lean/lakefile.lean` and must move together. A clean proof build takes about 15 seconds once dependencies are cached.

Changing the Rust breaks the proofs: turning `rotate_right(13)` into `rotate_right(12)` in `big_sigma0` makes the build fail at `big_sigma0.spec`.

## Not done

HMAC, ChaCha20, AES, elliptic curves, TLS, an OpenSSL-compatible API, and any claim about side channels (constant-time execution is not proven).
