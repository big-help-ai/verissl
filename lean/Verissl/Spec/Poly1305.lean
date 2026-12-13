import Verissl.Spec.Bytes

/-!
# Poly1305 specification (RFC 8439)

A direct transcription of RFC 8439, *ChaCha20 and Poly1305 for IETF Protocols*, June 2018,
section 2.5.1, with numbers as natural numbers. Like the other specs, this is trusted and independent
of the Rust code and of Aeneas.
-/

namespace Spec.Poly1305

/-- The prime 2¹³⁰ − 5. -/
def p : Nat := 2 ^ 130 - 5

/-- `le_bytes_to_num`: a byte string as a little-endian number. -/
def leBytesToNum : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leBytesToNum bs

/-- `num_to_16_le_bytes`: the low 128 bits of a number as 16 little-endian bytes. -/
def numTo16LeBytes (n : Nat) : List Byte :=
  (List.range 16).map fun i => BitVec.ofNat 8 (n / 256 ^ i)

/-- `clamp(r)`: r &= 0x0ffffffc0ffffffc0ffffffc0fffffff. -/
def clamp (r : Nat) : Nat := r &&& 0x0ffffffc0ffffffc0ffffffc0fffffff

/-- `poly1305_mac(msg, key)`: r is the clamped first half of the key and s the second half; each
16-byte block of the message, with the byte 0x01 appended, is added to the accumulator, which is
then multiplied by r modulo p; finally s is added. -/
def mac (msg key : List Byte) : List Byte :=
  let r := clamp (leBytesToNum (key.take 16))
  let s := leBytesToNum ((key.drop 16).take 16)
  let a := (List.range ((msg.length + 15) / 16)).foldl (init := 0) fun a i =>
    let n := leBytesToNum ((msg.drop (16 * i)).take 16 ++ [0x01])
    (r * (a + n)) % p
  numTo16LeBytes (a + s)

end Spec.Poly1305
