#!/usr/bin/env bash
# Builds the C library and runs the C tests in tests/.
set -euo pipefail
cd "$(dirname "$0")"
cargo build --release --quiet
lib=target/release/libverissl.a
native=""   # system libraries Rust's std needs when linked statically on Linux
if [ "$(uname -s)" = Linux ]; then native="-lpthread -ldl -lm"; fi
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cc -Wall -Werror -Iinclude tests/vectors.c "$lib" $native -o "$tmp/vectors"
"$tmp/vectors"
ossl="$(pkg-config --variable=prefix openssl 2>/dev/null || brew --prefix openssl@3)"
cc -Wall -Werror -I"$ossl/include" tests/openssl_dropin.c "$lib" $native -o "$tmp/dropin-verissl"
cc -Wall -Werror -I"$ossl/include" tests/openssl_dropin.c -L"$ossl/lib" -lcrypto -o "$tmp/dropin-openssl"
"$tmp/dropin-openssl" > "$tmp/openssl.txt"
"$tmp/dropin-verissl" > "$tmp/verissl.txt"
deps() { if command -v otool >/dev/null; then otool -L "$1"; else ldd "$1"; fi; }
deps "$tmp/dropin-openssl" | grep -q libcrypto || { echo "test bug: OpenSSL build does not link libcrypto" >&2; exit 1; }
if deps "$tmp/dropin-verissl" | grep -q libcrypto; then echo "verissl build linked libcrypto" >&2; exit 1; fi
diff "$tmp/openssl.txt" "$tmp/verissl.txt"
echo "OpenSSL-API program: same $(wc -l < "$tmp/verissl.txt" | tr -d ' ') outputs linked to verissl as to OpenSSL"
