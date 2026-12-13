import Verissl.Spec.Hmac

/-!
Checks the HMAC-SHA256 specification against RFC 4231 (test cases 1–4, 6 and 7; case 5 checks a
truncated output). Cases 6 and 7 use a 131-byte key, so they exercise the key-hashing branch.
-/

open Spec Spec.Hmac

#guard hex (hmac (List.replicate 20 0x0b) (ascii "Hi There")) =
  "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7"
#guard hex (hmac (ascii "Jefe") (ascii "what do ya want for nothing?")) =
  "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
#guard hex (hmac (List.replicate 20 0xaa) (List.replicate 50 0xdd)) =
  "773ea91e36800e46854db8ebd09181a72959098b3ef8c122d9635514ced565fe"
#guard hex (hmac ((List.range 25).map fun i => BitVec.ofNat 8 (i + 1)) (List.replicate 50 0xcd)) =
  "82558a389a443c0ea4cc819899f2083a85f0faa3e578f8077a2e3ff46729665b"
#guard hex (hmac (List.replicate 131 0xaa) (ascii "Test Using Larger Than Block-Size Key - Hash Key First")) =
  "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"
#guard hex (hmac (List.replicate 131 0xaa) (ascii "This is a test using a larger than block-size key and a larger than block-size data. The key needs to be hashed before being used by the HMAC algorithm.")) =
  "9b09ffa71b942fcb27635fbcd5b0e944bfdc63644f0713938a7f51535c3a35e2"
-- A key of exactly B bytes is used as is (reference from `openssl mac`).
#guard hex (hmac (List.replicate 64 0x6b) (ascii "msg")) =
  "d62ad25bb128e96ab6ef43464aaf2bb91b5b85f013381e9ba6be747e8d0911b2"
