# verissl agent notes

- Read `README.md` first: it says what is proven, what is trusted, and how to run `scripts/check.sh`.
- Never edit `lean/Verissl/Extracted/` by hand. Change `src/`, run `scripts/extract.sh`, commit both.
- Write Rust the way `src/sha256.rs` does so Aeneas can translate it and the proofs stay bit-vector goals: `while` loops, fixed-size arrays, `wrapping_*` arithmetic, and byte packing with shifts and `as` casts (not `from_be_bytes`/`to_be_bytes`, whose Lean models hide behind dependent casts).
- Do not use `bv_decide` or `native_decide` in proofs: they add `_native` axioms and `Verissl/Audit.lean` fails the build. Bit-vector identities go through `ext i hi; simp`, or by enumerating bit positions with `rcases` (see `pack_be`).
- Specs in `lean/Verissl/Spec/` must stay independent of Aeneas and the Rust code, and each new spec gets test vectors in `lean/Verissl/SpecTests/`.
- Aeneas proof guidance: the `documentation/` folder of the Aeneas repo (proof-strategies.md, crypto-verification.md, tactics-reference.md). The `step*?` tactic prints an expanded script; for a recursive loop spec whose arguments cannot be inferred, replace the recursive step with `step with <loop>.spec <args>`.
