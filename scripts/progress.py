#!/usr/bin/env python3
"""Draw docs/progress.svg: how many of OpenSSL's algorithms verissl has proven.

The denominator is docs/openssl-algorithms.txt, a snapshot of every algorithm entry OpenSSL's
providers offer (`openssl list -<kind>-algorithms`, the "@ provider" lines) for digests,
ciphers, MACs, KDFs, key exchange, signatures and KEMs. An entry counts as proven only when the
whole entry is covered by theorems that lean/Verissl/Audit.lean checks.

    scripts/progress.py            rewrite docs/progress.svg and the meter in docs/index.html
    scripts/progress.py --check    fail if either is stale
    scripts/progress.py --refresh  re-snapshot the algorithm list from the local `openssl`
"""

import html
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIST = ROOT / "docs/openssl-algorithms.txt"
SVG = ROOT / "docs/progress.svg"
SITE = ROOT / "docs/index.html"
SITE_START, SITE_END = "<!-- progress:start -->", "<!-- progress:end -->"
AUDIT = ROOT / "lean/Verissl/Audit.lean"
KINDS = ["digest", "cipher", "mac", "kdf", "key-exchange", "signature", "kem"]

# OpenSSL entry (kind, one of its names) -> the audited theorems that cover all of it.
# HMAC and the generic HKDF entries are only proven for SHA-256, so they do not count.
PROVEN = {
    ("digest", "SHA2-256"): ["sha256_correct"],
    ("digest", "SHA2-224"): ["sha224_correct"],
    ("digest", "SHA1"): ["sha1_correct"],
    ("digest", "MD5"): ["md5_correct"],
    ("digest", "RIPEMD-160"): ["ripemd160_correct"],
    ("digest", "SM3"): ["sm3_correct"],
    ("cipher", "SM4-ECB"): ["sm4_ecb_encrypt_correct", "sm4_ecb_decrypt_correct"],
    ("digest", "BLAKE2S-256"): ["blake2s_correct"],
    ("mac", "BLAKE2SMAC"): ["blake2s_correct"],
    ("digest", "BLAKE2B-512"): ["blake2b_correct"],
    ("mac", "BLAKE2BMAC"): ["blake2b_correct"],
    # SHA-3, SHAKE, Keccak and KECCAK-KMAC are the one Keccak sponge with fixed rates and domain bytes.
    ("digest", "SHA3-224"): ["keccak_correct"],
    ("digest", "SHA3-256"): ["keccak_correct"],
    ("digest", "SHA3-384"): ["keccak_correct"],
    ("digest", "SHA3-512"): ["keccak_correct"],
    ("digest", "SHAKE-128"): ["keccak_correct"],
    ("digest", "SHAKE-256"): ["keccak_correct"],
    ("digest", "KECCAK-224"): ["keccak_correct"],
    ("digest", "KECCAK-256"): ["keccak_correct"],
    ("digest", "KECCAK-384"): ["keccak_correct"],
    ("digest", "KECCAK-512"): ["keccak_correct"],
    ("digest", "KECCAK-KMAC-128"): ["keccak_correct"],
    ("digest", "KECCAK-KMAC-256"): ["keccak_correct"],
    ("mac", "SIPHASH"): ["siphash_correct", "siphash128_correct"],
    ("cipher", "ChaCha20"): ["chacha20_correct"],
    ("cipher", "ChaCha20-Poly1305"): ["aead_seal_correct", "aead_open_correct"],
    ("mac", "POLY1305"): ["poly1305_correct"],
    ("kdf", "HKDF-SHA256"): ["hkdf_extract_correct", "hkdf_expand_correct"],
    ("key-exchange", "X25519"): ["x25519_correct"],
}


def refresh():
    version = subprocess.run(
        ["openssl", "version"], capture_output=True, text=True, check=True
    ).stdout.strip()
    lines = [f"# {version}: provider algorithm entries, one per line (kind<TAB>entry)"]
    for kind in KINDS:
        out = subprocess.run(
            ["openssl", "list", f"-{kind}-algorithms"],
            capture_output=True,
            text=True,
            check=True,
        ).stdout
        lines += [
            f"{kind}\t{line.strip()}" for line in out.splitlines() if " @ " in line
        ]
    LIST.write_text("\n".join(lines) + "\n")


def entries():
    rows = [
        line.split("\t", 1)
        for line in LIST.read_text().splitlines()
        if line and not line.startswith("#")
    ]
    return [
        (kind, [n.strip() for n in re.sub(r"[{}]|@.*", "", entry).split(",")])
        for kind, entry in rows
    ]


def proven(rows):
    audited = set(re.findall(r"#print axioms verissl\.(\w+)", AUDIT.read_text()))
    done = []
    for (kind, name), theorems in PROVEN.items():
        if not any(k == kind and name in names for k, names in rows):
            sys.exit(f"{kind} {name} is not in {LIST.name}")
        if missing := [t for t in theorems if t not in audited]:
            sys.exit(f"{name}: {missing} not checked in Audit.lean")
        done.append(name)
    return done


def svg(done, total):
    pct = 100 * len(done) / total
    w, bar_w = 880, 820
    fill = max(bar_w * len(done) / total, 8)
    return f"""<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="150" viewBox="0 0 {w} 150" role="img" aria-label="{pct:.1f}% of OpenSSL's algorithms proven">
  <rect width="{w}" height="150" rx="14" fill="#0e1116"/>
  <text x="30" y="48" font-family="-apple-system,Segoe UI,Helvetica,Arial,sans-serif" font-size="26" font-weight="700" fill="#e6edf3">OpenSSL verified: {pct:.1f}%</text>
  <text x="{w - 30}" y="48" text-anchor="end" font-family="-apple-system,Segoe UI,Helvetica,Arial,sans-serif" font-size="18" fill="#9da7b3">{len(done)} of {total} algorithms proven in Lean</text>
  <rect x="30" y="68" width="{bar_w}" height="34" rx="8" fill="#21262d"/>
  <rect x="30" y="68" width="{fill:.1f}" height="34" rx="8" fill="#3fb950"/>
  <text x="30" y="130" font-family="ui-monospace,SFMono-Regular,Menlo,monospace" font-size="15" fill="#7d8590">{" · ".join(done)}</text>
</svg>
"""


def label(names):
    """A readable name for an entry: its first name that is not an OID."""
    return next((n for n in names if not n[0].isdigit()), names[0])


def site_meter(rows, done):
    """The meter on the website: one cell per OpenSSL entry, proven ones filled."""
    pct = 100 * len(done) / len(rows)
    on = ' class="on"'
    cells = "".join(
        f'<i{on if any((kind, n) in PROVEN for n in names) else ""} title="{html.escape(label(names))}"></i>'
        for kind, names in rows
    )
    return f"""{SITE_START}
<p class="meter-figure"><span class="meter-pct">{pct:.1f}%</span> <span class="meter-of">of OpenSSL's algorithms proven: {len(done)} of {len(rows)}</span></p>
<div class="meter" role="img" aria-label="{len(done)} of {len(rows)} OpenSSL algorithms proven">{cells}</div>
<p class="meter-names">Proven: {", ".join(done)}</p>
{SITE_END}"""


def main():
    if "--refresh" in sys.argv:
        refresh()
    rows = entries()
    done = proven(rows)
    out = svg(done, len(rows))
    page = SITE.read_text()
    a, b = page.index(SITE_START), page.index(SITE_END) + len(SITE_END)
    new_page = page[:a] + site_meter(rows, done) + page[b:]
    if "--check" in sys.argv:
        if not SVG.exists() or SVG.read_text() != out or page != new_page:
            sys.exit(
                "docs/progress.svg or docs/index.html is stale: run scripts/progress.py"
            )
        return
    SVG.write_text(out)
    SITE.write_text(new_page)


main()
