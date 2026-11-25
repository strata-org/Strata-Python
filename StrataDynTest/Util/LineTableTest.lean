/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Util.LineTable
meta import StrataDyn.Util.LineTable
meta import StrataDynTest.ScaleTiming

set_option autoImplicit false

/-! # Lines and columns of UTF-8 bytes

Line starts after line feeds; columns that count characters, not bytes; CRLF line ends; offsets at
the end of the bytes and past it; the byte ranges of lines; and the positions on one line of 20,000
and of 80,000 characters. -/

namespace Strata.Dyn.Util.LineTableTest

open Strata.Dyn.Util

/-- The line table of the text `t`. -/
def tableOf (t : String) : LineTable := LineTable.ofBytes t.toUTF8

#guard (tableOf "").lineStarts == #[0]
#guard (tableOf "a\nbc\n\nd").lineStarts == #[0, 2, 5, 6]
-- "é" is two bytes and one column; "😀" is four bytes and one column.
#guard [0, 4, 6, 10, 11, 12].map (tableOf "s = é😀\nx").lineCol ==
  [some (1, 1), some (1, 5), some (1, 6), some (1, 7), some (2, 1), some (2, 2)]
-- A carriage return before a line feed stays on its line.
#guard [5, 6, 7].map (tableOf "a = 1\r\nb").lineCol == [some (1, 6), some (1, 7), some (2, 1)]
-- The end of the bytes has a position; an offset past it has none.
#guard (tableOf "ab").lineCol 2 == some (1, 3)
#guard (tableOf "ab").lineCol 3 == none
#guard (tableOf "a\n").lineCol 2 == some (2, 1)
-- The ranges of lines leave out their line ends.
#guard [0, 1, 2, 3, 4].map (tableOf "ab\r\ncd\n\n").lineRange ==
  [none, some (0, 2), some (4, 6), some (7, 7), some (8, 8)]
#guard (tableOf "ab\r\ncd\n\n").lineRange 5 == none
#guard [true, false, false].zip [0x80, 0x7F, 0xC3] |>.all fun (r, b) => LineTable.isContinuation b == r
-- An offset inside a character has the column of the character after it.
#guard [4, 5, 6, 7].map (tableOf "s = é😀").lineCol == [some (1, 5), some (1, 6), some (1, 6), some (1, 7)]
#guard (tableOf "s = é😀").charsBefore == #[0, 1, 2, 3, 4, 5, 5, 6, 6, 6, 6]

/-- One line of `m` characters "é", two bytes each, and the offset of each character. -/
def longLine (m : Nat) : LineTable × List Nat :=
  (tableOf (String.ofList (List.replicate m 'é')), (List.range m).map (2 * ·))

-- The column of each character's offset, and the offset of each column, on one line of 20,000 and
-- of 80,000 characters: the time of a position doesn't grow with the length of its line.
#guard_msgs in
#eval Strata.Dyn.ScaleTiming.scalesLinearly "the positions on one long line" 20000
  (Strata.Dyn.ScaleTiming.fourfold longLine)
  fun (t, offs) => offs.all fun i => t.lineCol i == some (1, i / 2 + 1)
#guard_msgs in
#eval Strata.Dyn.ScaleTiming.scalesLinearly "the offsets on one long line" 20000
  (Strata.Dyn.ScaleTiming.fourfold longLine)
  fun (t, offs) => offs.all fun i => t.offsetOf 1 (i / 2 + 1) == some i

-- The offset of a line and a column: at a character's start, at the line feed, at the end; none
-- past the line's end or at 0.
#guard [1, 5, 6, 7, 8].map ((tableOf "s = é😀\nx").offsetOf 1) == [some 0, some 4, some 6, some 10, none]
#guard [(2, 1), (2, 2), (2, 3), (0, 1), (1, 0), (3, 1)].map (fun (l, c) => (tableOf "s = é😀\nx").offsetOf l c) ==
  [some 11, some 12, none, none, none, none]
#guard (tableOf "s = é😀").charStarts == #[0, 1, 2, 3, 4, 6, 10]

end Strata.Dyn.Util.LineTableTest
