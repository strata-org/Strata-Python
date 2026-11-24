/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

set_option autoImplicit false

/-!
# SHA-256

`digest` computes the SHA-256 digest of a byte array (FIPS 180-4, §6.2), and `hex` writes it as 64
lowercase hexadecimal digits. The functions are total, and their time is linear in the message's
length: each 64-byte block of the message is compressed once, read in place, and only the last one
or two blocks, which hold the padding, are copied.
-/

namespace Strata.Dyn.Util.Sha256

@[expose] public section

/-- The round constants: the first 32 bits of the fractional parts of the cube roots of the first
64 primes. -/
def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The eight working words of the hash. -/
structure State where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

/-- The initial hash value: the first 32 bits of the fractional parts of the square roots of the
first 8 primes. -/
def initial : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

/-- `x` rotated right by `n` bits, for `0 < n < 32`. -/
@[inline] def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The big-endian 32-bit word at byte offset `i` of `bytes`. -/
@[inline] def wordAt (bytes : ByteArray) (i : Nat) : UInt32 :=
  (bytes[i]!.toUInt32 <<< 24) ||| (bytes[i + 1]!.toUInt32 <<< 16) |||
    (bytes[i + 2]!.toUInt32 <<< 8) ||| bytes[i + 3]!.toUInt32

/-- The message schedule `w` with its words from `i` to 15 read from the 64-byte block at byte
offset `off` of `bytes`. -/
def load (bytes : ByteArray) (off : Nat) (w : Array UInt32) (i : Nat) : Array UInt32 :=
  if i < 16 then load bytes off (w.set! i (wordAt bytes (off + 4 * i))) (i + 1) else w
termination_by 16 - i

/-- The message schedule `w` with its words from `i` to 63 computed from the words before them. -/
def expand (w : Array UInt32) (i : Nat) : Array UInt32 :=
  if i < 64 then
    let x := w[i - 15]!
    let y := w[i - 2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    expand (w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)) (i + 1)
  else w
termination_by 64 - i

/-- The working words after the rounds from `i` to 63 with the message schedule `w`, from the
words `a` to `h`. The words are arguments rather than a `State`, so that no round allocates. -/
def rounds (w : Array UInt32) (i : Nat) (a b c d e f g h : UInt32) : State :=
  if i < 64 then
    let t1 := h + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) +
      roundConstants[i]! + w[i]!
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    rounds w (i + 1) (t1 + t2) a b c (d + t1) e f g
  else ⟨a, b, c, d, e, f, g, h⟩
termination_by 64 - i

/-- The hash `st` after the 64-byte block at byte offset `off` of `bytes`. `w` is the message
schedule's buffer of 64 words, which the block overwrites; it is returned so that the next block
reuses it in place. -/
def compress (st : State) (w : Array UInt32) (bytes : ByteArray) (off : Nat) :
    State × Array UInt32 :=
  let w := expand (load bytes off w 0) 16
  let s := rounds w 0 st.a st.b st.c st.d st.e st.f st.g st.h
  (⟨st.a + s.a, st.b + s.b, st.c + s.c, st.d + s.d, st.e + s.e, st.f + s.f, st.g + s.g, st.h + s.h⟩, w)

/-- The last one or two blocks of a message of `size` bytes whose last `rest` bytes don't fill a
block: those bytes, the byte 0x80, zeros, and the message's length in bits as a 64-bit big-endian
number (FIPS 180-4, §5.1.1). -/
def padding (rest : ByteArray) (size : Nat) : ByteArray := Id.run do
  let blocks := if rest.size < 56 then 1 else 2
  let mut out := rest.push 0x80
  for _ in [0:64 * blocks - 8 - out.size] do
    out := out.push 0
  let bits := 8 * size
  for i in [0:8] do
    out := out.push (bits >>> (8 * (7 - i))).toUInt8
  return out

/-- The four bytes of `x`, big-endian, after `out`. -/
@[inline] def pushWord (out : ByteArray) (x : UInt32) : ByteArray :=
  ((out.push (x >>> 24).toUInt8).push (x >>> 16).toUInt8 |>.push (x >>> 8).toUInt8).push x.toUInt8

/-- The eight words of `st`, big-endian, one after the other: 32 bytes. -/
def State.toBytes (st : State) : ByteArray :=
  [st.a, st.b, st.c, st.d, st.e, st.f, st.g, st.h].foldl pushWord (ByteArray.emptyWithCapacity 32)

/-- The hash after every block of `msg` and of its padding. -/
def final (msg : ByteArray) : State := Id.run do
  let full := msg.size / 64
  let mut st := initial
  let mut w : Array UInt32 := Array.replicate 64 0
  for j in [0:full] do
    (st, w) := compress st w msg (64 * j)
  let tail := padding (msg.extract (64 * full) msg.size) msg.size
  for j in [0:tail.size / 64] do
    (st, w) := compress st w tail (64 * j)
  return st

/-- The SHA-256 digest of `msg`: 32 bytes (`digest_size`). -/
def digest (msg : ByteArray) : ByteArray := (final msg).toBytes

/-- The lowercase hexadecimal digit of `n`, for `n < 16`. -/
def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

/-- The bytes `b` as lowercase hexadecimal digits, two per byte. -/
def toHex (b : ByteArray) : String :=
  b.data.foldl (fun s (x : UInt8) => (s.push (hexDigit (x >>> 4))).push (hexDigit (x &&& 0xF))) ""

/-- The SHA-256 digest of `msg` as 64 lowercase hexadecimal digits. -/
def hex (msg : ByteArray) : String := toHex (digest msg)

end

end Strata.Dyn.Util.Sha256
