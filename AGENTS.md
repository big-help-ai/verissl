# verissl agent notes

- Read `README.md` first: it says what is proven, what is trusted, and how to run `scripts/check.sh`.
- Never edit `lean/Verissl/Extracted/` by hand. Change `src/`, run `scripts/extract.sh`, commit both.
- Write Rust the way `src/sha256.rs` does so Aeneas can translate it and the proofs stay bit-vector goals: `while` loops, fixed-size arrays, `wrapping_*` arithmetic, and byte packing with shifts and `as` casts (not `from_be_bytes`/`to_be_bytes`, whose Lean models hide behind dependent casts).
- Do not use `bv_decide` or `native_decide` in proofs: they add `_native` axioms and `Verissl/Audit.lean` fails the build. Bit-vector identities go through `ext i hi; simp`, or by enumerating bit positions with `rcases` (see `pack_be`).
- Specs in `lean/Verissl/Spec/` must stay independent of Aeneas and the Rust code, and each new spec gets test vectors in `lean/Verissl/SpecTests/`.
- Aeneas proof guidance: the `documentation/` folder of the Aeneas repo (proof-strategies.md, crypto-verification.md, tactics-reference.md). The `step*?` tactic prints an expanded script; for a recursive loop spec whose arguments cannot be inferred, replace the recursive step with `step with <loop>.spec <args>`.
- Keep each Rust function small (roughly 20 operations). `step*` and `omega` slow down sharply on long straight-line code; split it into helpers with their own specs (as `poly1305::mul` uses `dot5` and `carry`, and `x25519::fe_reduce` uses `reduce_q` and `sub_pq`).
- Limb arithmetic follows one pattern: specs state the value `lv` modulo p plus per-limb bounds, the reduction identity is a `ring` lemma (`fold_identity`), and carry chains are closed by `omega` after `simp` turns shifts and masks into `/` and `%` by powers of two. When `omega` fails on goals mixing `% 2^64` casts with `% p`, first remove the no-op mods with `simp (disch := omega) only [Nat.mod_eq_of_lt]` (see `limb51_omega`).
- Finite checks over constant tables use `decide +kernel` (see `pbits`), which adds no axioms; never `native_decide`.
- Reuse the shared helpers instead of re-proving them: `bytes`/`msgBytes`/`list_ext_getElem!` (SHA-256 proofs), `vbytes`/`append`/`take_succ`/`cast_usize_bv` (`Proofs/Bytes.lean`), `five`/`index5`/`select` and the load/limb lemmas (Poly1305 proofs).
- When a new algorithm is proven, add its OpenSSL entry and theorems to `PROVEN` in `scripts/progress.py` and run it to redraw the README progress bar.
