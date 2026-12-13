import Verissl.Spec.X25519
import Verissl.SpecTests.Poly1305

/-!
Checks the X25519 specification against RFC 7748 section 5.2 (two vectors and one round of the
iterated test), against the `cryptography` Python package for a scalar and coordinate of all 0xff
bytes (bit 255 set and u ≥ p), and checks that `powMod` really computes z^(p−2), the inverse.
-/

open Spec Spec.X25519

#guard hex (x25519 (unhex "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4")
    (unhex "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c")) =
  "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"
#guard hex (x25519 (unhex "4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d")
    (unhex "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493")) =
  "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957"
#guard hex (x25519 (unhex "0900000000000000000000000000000000000000000000000000000000000000")
    (unhex "0900000000000000000000000000000000000000000000000000000000000000")) =
  "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079"
#guard hex (x25519 (List.replicate 32 0xff) (List.replicate 32 0xff)) =
  "96186d56afdbfeda62f0d07168fa8b142b3d8530e9705fd818cfd33591ea927f"

-- powMod with exponent p − 2 inverts: z · z^(p−2) = 1 modulo p.
#guard (12345 * powMod 12345 (p - 2) 255) % p = 1
#guard ((p - 1) * powMod (p - 1) (p - 2) 255) % p = 1
