/-!
# Bytes and words

Shared vocabulary for the specifications: bytes are `BitVec 8`, and multi-byte integers are read and
written in big- or little-endian order. Nothing here depends on Aeneas or on the Rust code.
-/

namespace Spec

abbrev Byte := BitVec 8
abbrev Word := BitVec 32

/-- Big-endian: `b₀` is the most significant byte. -/
def wordBE (b₀ b₁ b₂ b₃ : Byte) : Word := b₀ ++ b₁ ++ b₂ ++ b₃

/-- Little-endian: `b₀` is the least significant byte. -/
def wordLE (b₀ b₁ b₂ b₃ : Byte) : Word := b₃ ++ b₂ ++ b₁ ++ b₀

/-- The four bytes of a word, most significant first. -/
def wordToBE (x : Word) : List Byte :=
  [x.extractLsb' 24 8, x.extractLsb' 16 8, x.extractLsb' 8 8, x.extractLsb' 0 8]

/-- The four bytes of a word, least significant first. -/
def wordToLE (x : Word) : List Byte :=
  [x.extractLsb' 0 8, x.extractLsb' 8 8, x.extractLsb' 16 8, x.extractLsb' 24 8]

/-- The eight bytes of a 64-bit integer, most significant first. -/
def u64ToBE (x : BitVec 64) : List Byte :=
  (List.range 8).map fun i => x.extractLsb' (8 * (7 - i)) 8

/-- The eight bytes of a 64-bit integer, least significant first. -/
def u64ToLE (x : BitVec 64) : List Byte :=
  (List.range 8).map fun i => x.extractLsb' (8 * i) 8

/-- The `i`-th big-endian word of a byte string (bytes `4i … 4i+3`). -/
def wordBEAt (m : List Byte) (i : Nat) : Word :=
  wordBE m[4 * i]! m[4 * i + 1]! m[4 * i + 2]! m[4 * i + 3]!

/-- The `i`-th little-endian word of a byte string (bytes `4i … 4i+3`). -/
def wordLEAt (m : List Byte) (i : Nat) : Word :=
  wordLE m[4 * i]! m[4 * i + 1]! m[4 * i + 2]! m[4 * i + 3]!

/-- Splits a byte string into consecutive blocks of `n` bytes; a shorter tail is dropped. -/
def blocks (n : Nat) (m : List Byte) : List (List Byte) :=
  (List.range (m.length / n)).map fun i => (m.drop (n * i)).take n

/-- A byte string as a little-endian number (RFC 8439 `le_bytes_to_num`, RFC 7748
`decodeLittleEndian`). -/
def leBytesToNum : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leBytesToNum bs

/-- A string literal as bytes (UTF-8), for test vectors. -/
def ascii (s : String) : List Byte := s.toUTF8.toList.map (·.toBitVec)

/-- Lower-case hex rendering, for test vectors. -/
def hex (m : List Byte) : String :=
  String.join <| m.map fun b =>
    let d := fun (n : Nat) => if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
    String.ofList [d (b.toNat / 16), d (b.toNat % 16)]

end Spec
