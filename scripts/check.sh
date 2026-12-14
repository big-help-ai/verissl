#!/usr/bin/env bash
# Full check: Rust test vectors, re-extraction (must leave the committed Lean unchanged), proofs.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
cargo test --quiet
capi/test.sh                  # C API: RFC vectors, and an OpenSSL-API program linked to verissl
scripts/progress.py --check   # README progress bar matches the audited theorems
scripts/extract.sh
git diff --exit-code -- lean/Verissl/Extracted || { echo "Extracted Lean is stale: commit the regenerated files" >&2; exit 1; }
cd lean
PATH="$HOME/.elan/bin:$PATH" lake build   # includes Verissl/Audit.lean, which fails on sorry or extra axioms
