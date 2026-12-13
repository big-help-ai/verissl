import Verissl.Spec.Bytes

/-!
# ChaCha20 specification (RFC 8439)

A direct transcription of RFC 8439, *ChaCha20 and Poly1305 for IETF Protocols*, June 2018,
section 2.1–2.4. Words are `BitVec 32`, so `+` is addition modulo 2³². Like the other specs, this is
trusted and independent of the Rust code and of Aeneas.
-/

namespace Spec.Chacha20

/-- `<<<`, rotation to the left. -/
def ROTL (n : Nat) (x : Word) : Word := x.rotateLeft n

/-- 2.1: the quarter round on four words. -/
def quarterRound (a b c d : Word) : Word × Word × Word × Word :=
  let a := a + b; let d := ROTL 16 (d ^^^ a)
  let c := c + d; let b := ROTL 12 (b ^^^ c)
  let a := a + b; let d := ROTL 8 (d ^^^ a)
  let c := c + d; let b := ROTL 7 (b ^^^ c)
  (a, b, c, d)

/-- 2.2: QUARTERROUND(x, y, z, w) applies the quarter round to those four words of the state. -/
def QUARTERROUND (s : List Word) (x y z w : Nat) : List Word :=
  let (a, b, c, d) := quarterRound s[x]! s[y]! s[z]! s[w]!
  (((s.set x a).set y b).set z c).set w d

/-- 2.3.1 `inner_block`: a column round, then a diagonal round. -/
def innerBlock (s : List Word) : List Word :=
  let s := QUARTERROUND s 0 4 8 12
  let s := QUARTERROUND s 1 5 9 13
  let s := QUARTERROUND s 2 6 10 14
  let s := QUARTERROUND s 3 7 11 15
  let s := QUARTERROUND s 0 5 10 15
  let s := QUARTERROUND s 1 6 11 12
  let s := QUARTERROUND s 2 7 8 13
  QUARTERROUND s 3 4 9 14

/-- 2.3: the state is the four constants, the key as eight little-endian words, the block counter,
and the nonce as three little-endian words. -/
def initState (key : List Byte) (counter : Word) (nonce : List Byte) : List Word :=
  [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++ (List.range 8).map (wordLEAt key) ++
    [counter] ++ (List.range 3).map (wordLEAt nonce)

/-- 2.3.1 `chacha20_block`: ten double rounds, add the initial state, serialize little-endian. -/
def block (key : List Byte) (counter : Word) (nonce : List Byte) : List Byte :=
  let state := initState key counter nonce
  let working := (List.range 10).foldl (fun s _ => innerBlock s) state
  (List.zipWith (· + ·) state working).flatMap wordToLE

/-- 2.4.1 `chacha20_encrypt`: each full 64-byte block of the plaintext is XORed with the key stream
block for counter + j; a final partial block uses the first bytes of the next key stream block. -/
def encrypt (key : List Byte) (counter : Word) (nonce : List Byte) (P : List Byte) : List Byte :=
  let full := (List.range (P.length / 64)).flatMap fun j =>
    List.zipWith (· ^^^ ·) ((P.drop (64 * j)).take 64) (block key (counter + BitVec.ofNat 32 j) nonce)
  let j := P.length / 64
  let rest :=
    if P.length % 64 ≠ 0 then
      (List.zipWith (· ^^^ ·) (P.drop (64 * j)) (block key (counter + BitVec.ofNat 32 j) nonce)).take
        (P.length % 64)
    else []
  full ++ rest

end Spec.Chacha20
