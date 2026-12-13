#!/usr/bin/env bash
# Regenerates lean/Verissl/Extracted from the Rust sources: Rust → (Charon) LLBC → (Aeneas) Lean.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
AENEAS_DIR="${AENEAS_DIR:-$HOME/.local/opt/aeneas}"
export PATH="$HOME/.cargo/bin:$PATH"   # rustup's proxies, so Charon finds its pinned nightly
cd "$root"
mkdir -p build
"$AENEAS_DIR/charon" cargo --preset=aeneas --dest-file build/verissl.llbc
"$AENEAS_DIR/aeneas" -backend lean -dest lean -subdir Verissl/Extracted -namespace verissl \
  -split-files -no-progress-bar -abort-on-error -loops-to-rec build/verissl.llbc
