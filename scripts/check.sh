#!/usr/bin/env bash
# Full check: Rust test vectors, re-extraction (must leave the committed Lean unchanged), proofs.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
cargo test --quiet
scripts/extract.sh
git diff --exit-code -- lean/Verissl/Extracted || { echo "Extracted Lean is stale: commit the regenerated files" >&2; exit 1; }
cd lean
PATH="$HOME/.elan/bin:$PATH" lake build
# No proof may rely on sorry or on extra axioms.
PATH="$HOME/.elan/bin:$PATH" lake env lean Verissl/Audit.lean
