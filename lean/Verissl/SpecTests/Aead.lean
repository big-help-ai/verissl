import Verissl.Spec.Aead
import Verissl.SpecTests.Poly1305

/-!
Checks the ChaCha20-Poly1305 specification against RFC 8439: the Poly1305 key generation example
(2.6.2) and the AEAD example (2.8.2), whose 12-byte additional data and 114-byte plaintext both need
padding. Decrypting the result gives the plaintext back, and a changed tag is rejected.
-/

open Spec Spec.Aead

#guard hex (poly1305KeyGen (unhex "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f")
    (unhex "000000000001020304050607")) =
  "8ad5a08b905f81cc815040274ab29471a833b637e3fd0da508dbb8e2fdd1a646"

def aeadKey := unhex "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
def aeadNonce := unhex "070000004041424344454647"
def aeadAad := unhex "50515253c0c1c2c3c4c5c6c7"
def aeadPt := ascii "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."

#guard hex (aeadEncrypt aeadKey aeadNonce aeadAad aeadPt).1 =
  "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d6" ++
  "3dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b36" ++
  "92ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc" ++
  "3ff4def08e4b7a9de576d26586cec64b6116"
#guard hex (aeadEncrypt aeadKey aeadNonce aeadAad aeadPt).2 = "1ae10b594f09e26a7e902ecbd0600691"
#guard aeadDecrypt aeadKey aeadNonce aeadAad (aeadEncrypt aeadKey aeadNonce aeadAad aeadPt).1
    (aeadEncrypt aeadKey aeadNonce aeadAad aeadPt).2 = some aeadPt
#guard aeadDecrypt aeadKey aeadNonce aeadAad (aeadEncrypt aeadKey aeadNonce aeadAad aeadPt).1
    (unhex "1ae10b594f09e26a7e902ecbd0600690") = none
