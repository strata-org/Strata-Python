/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

set_option autoImplicit false

/-!
# Lines and columns of UTF-8 bytes

A `LineTable` holds the bytes of a UTF-8 text, the byte offset at which each of its lines starts,
for each offset the number of characters that start before it, and the offset at which each
character starts.
`LineTable.lineCol` turns a byte offset into a 1-based line and a 1-based column counted in Unicode
characters, so a front end reports positions as a reader counts them, whatever byte offsets its
parser gives. A line ends after each line feed; a carriage return before it stays on its line.

The table is built in time linear in the number of bytes. A line is found by binary search, and a column is
the difference of two of the counts of characters, so a position costs time logarithmic in the
number of lines, whatever the length of its line; `offsetOf` finds the offset of a line and a column
in the same time, by the start of the character. The functions are total, unlike those of Lean's
`FileMap`, which are `partial`.
-/

namespace Strata.Dyn.Util

@[expose] public section

/-- The bytes of a UTF-8 text, with their line table. -/
structure LineTable where
  bytes : ByteArray
  /-- The byte offset at which each line starts, in order; the first is 0. -/
  lineStarts : Array Nat
  /-- For each offset from 0 to the number of bytes, the number of characters that start before
  it. -/
  charsBefore : Array Nat
  /-- The offset at which each character starts, in order, and then the number of bytes. -/
  charStarts : Array Nat

namespace LineTable

/-- Whether byte `b` continues a UTF-8 character rather than starting one. -/
def isContinuation (b : UInt8) : Bool := b &&& 0xC0 == 0x80

/-- The offsets at which the lines of `bytes` start: 0, and each offset right after a line feed. -/
def lineStartsOf (bytes : ByteArray) : Array Nat := Id.run do
  let mut acc := #[0]
  for i in [0:bytes.size] do
    if bytes[i]! == 10 then acc := acc.push (i + 1)
  return acc

/-- For each offset of `bytes` from 0 to their number, the number of characters that start before
it: the bytes before it that don't continue a character. -/
def charsBeforeOf (bytes : ByteArray) : Array Nat := Id.run do
  let mut acc := Array.mkEmpty (bytes.size + 1)
  let mut n := 0
  acc := acc.push 0
  for i in [0:bytes.size] do
    if !isContinuation bytes[i]! then n := n + 1
    acc := acc.push n
  return acc

/-- The offsets of `bytes` at which a character starts, in order, and then their number. -/
def charStartsOf (bytes : ByteArray) : Array Nat := Id.run do
  let mut acc := #[]
  for i in [0:bytes.size] do
    if !isContinuation bytes[i]! then acc := acc.push i
  return acc.push bytes.size

/-- The line table of `bytes`. -/
def ofBytes (bytes : ByteArray) : LineTable :=
  { bytes, lineStarts := lineStartsOf bytes, charsBefore := charsBeforeOf bytes,
    charStarts := charStartsOf bytes }

/-- The number of offsets in the sorted array `starts` that are at most `off`, by binary search
between `lo` and `hi`; every offset before `lo` is at most `off`, and none from `hi` on is. -/
def countAtMost (starts : Array Nat) (off lo hi : Nat) : Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if starts[mid]! ≤ off then countAtMost starts off (mid + 1) hi else countAtMost starts off lo mid
  else lo
termination_by hi - lo

/-- The 1-based line of byte offset `off`: the number of lines that start at or before it. -/
def lineOf (t : LineTable) (off : Nat) : Nat :=
  countAtMost t.lineStarts off 0 t.lineStarts.size

/-- The 1-based column of byte offset `off` on the line that starts at `start`, in characters: one
more than the number of characters that start from `start` to before `off`. -/
def colOf (t : LineTable) (start off : Nat) : Nat :=
  (t.charsBefore[off]?.getD 0) - (t.charsBefore[start]?.getD 0) + 1

/-- The 1-based line and the 1-based column, in characters, of byte offset `off`, if it is at most
the number of bytes. -/
def lineCol (t : LineTable) (off : Nat) : Option (Nat × Nat) :=
  if off ≤ t.bytes.size then
    let line := t.lineOf off
    some (line, t.colOf t.lineStarts[line - 1]! off)
  else none

/-- The byte range of line `n` (1-based), without its line feed and a carriage return before it,
if the text has that line. -/
def lineRange (t : LineTable) (n : Nat) : Option (Nat × Nat) := do
  if n == 0 then none
  let start ← t.lineStarts[n - 1]?
  let stop := (t.lineStarts[n]?.map (· - 1)).getD t.bytes.size
  let stop := if stop > start && t.bytes[stop - 1]! == 13 then stop - 1 else stop
  return (start, stop)

/-- The byte offset whose position `lineCol` gives as line `line` and column `col`, if the text has
one: the offset after the first `col - 1` characters of the line, which is at most the offset of
its line feed. A position past the line's end, or at line or column 0, has none. -/
def offsetOf (t : LineTable) (line col : Nat) : Option Nat := do
  if line == 0 || col == 0 then none
  let start ← t.lineStarts[line - 1]?
  let off ← t.charStarts[(t.charsBefore[start]?.getD 0) + (col - 1)]?
  if t.lineCol off == some (line, col) then some off else none

end LineTable

end

end Strata.Dyn.Util
