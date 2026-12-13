#!/usr/bin/env bash
# Downloads the pinned Aeneas release (which bundles Charon) and the Rust nightly Charon needs.
# Installs into $AENEAS_DIR (default ~/.local/opt/aeneas). Needs gh, rustup and elan.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
source "$here/toolchain.env"
AENEAS_DIR="${AENEAS_DIR:-$HOME/.local/opt/aeneas}"
os="$(uname -s)"; arch="$(uname -m)"
case "$os-$arch" in
  Darwin-arm64) asset=aeneas-macos-aarch64.tar.gz ;;
  Linux-x86_64) asset=aeneas-linux-x86_64.tar.gz ;;
  Linux-aarch64) asset=aeneas-linux-aarch64.tar.gz ;;
  *) echo "no Aeneas release for $os-$arch" >&2; exit 1 ;;
esac
tmp="$(mktemp -d)"
gh release download "$AENEAS_RELEASE" -R AeneasVerif/aeneas -p "$asset" -D "$tmp"
mkdir -p "$AENEAS_DIR"
tar xzf "$tmp/$asset" -C "$AENEAS_DIR"
rm -rf "$tmp"
rustup toolchain install "$CHARON_RUST_TOOLCHAIN" --profile minimal -c rustc-dev -c llvm-tools -c rust-src
echo "Aeneas and Charon installed in $AENEAS_DIR"
