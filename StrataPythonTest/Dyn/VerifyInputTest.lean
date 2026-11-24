/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Input
meta import StrataPython.Dyn.Verify.Input

set_option autoImplicit false

/-! # The verify command's syntax tree

The checks of a tree's ranges against the script's bytes (past the end, backwards, inside a
character, two aliases or two scope-opening nodes with one range, zero-width ranges), the layout of
an inserted import, a long sequence, and the reading of bytes that aren't Ion. -/

namespace StrataPython.Dyn.VerifyInputTest

open Strata.Dyn.Verify StrataPython.Dyn.Verify StrataDDM

/-- The script's bytes for the text `t`. -/
def src (t : String) : Source := Source.ofText t

/-! ## The tree's ranges -/

def R (a b : Nat) : SourceRange := ⟨⟨a⟩, ⟨b⟩⟩
/-- The empty range at 0, which the nodes that CPython gives no location get. -/
def z : SourceRange := R 0 0

def name (r : SourceRange) (n : String) : StrataPython.expr SourceRange := .Name r ⟨z, n⟩ (.Load z)
def imp (r : SourceRange) (aliases : List SourceRange) : StrataPython.stmt SourceRange :=
  .Import r ⟨z, aliases.toArray.map fun a => .mk_alias a ⟨z, "os"⟩ ⟨z, none⟩⟩
def comp (r : SourceRange) : StrataPython.stmt SourceRange :=
  .Expr r (.ListComp r (name (R r.start.byteIdx (r.start.byteIdx + 1)) "a") ⟨z, #[]⟩)
def use (r : SourceRange) (n : String) : StrataPython.stmt SourceRange := .Expr r (name r n)

-- "import os\n[a]\n[a]\n"
def three : Source := src "import os\n[a]\n[a]\n"

def problemOf (s : Source) (stmts : List (StrataPython.stmt SourceRange)) : Option String :=
  checkRanges s stmts.toArray

-- A tree whose located nodes have their own ranges fits, though the unlocated ones are all at 0.
#guard problemOf three [imp (R 0 9) [R 7 9], comp (R 10 13), comp (R 14 17)] == none
#guard problemOf three [] == none
-- Ranges that don't fit the source.
#guard problemOf three [use (R 10 99) "a"] ==
  some "the tree doesn't match the source: the node Expr at bytes 10 to 99 ends past the source"
#guard problemOf three [use (R 12 10) "a"] ==
  some "the tree doesn't match the source: the node Expr at bytes 12 to 10 ends before it starts"
#guard problemOf (src "s = 'é'\n") [use (R 5 6) "s"] ==
  some "the tree doesn't match the source: the node Expr at bytes 5 to 6 cuts a character"
-- Two aliases, or two nodes that open a scope, with one range.
#guard problemOf three [imp (R 0 9) [R 7 9, R 7 9]] ==
  some "the tree doesn't match the source: two import aliases have the same range, bytes 7 to 9"
#guard problemOf three [comp (R 10 13), comp (R 10 13)] ==
  some "the tree doesn't match the source: two nodes that open a scope have the same range, bytes 10 to 13"
-- Zero-width ranges, as inserted nodes have: one at a free offset fits; two at one offset, or one
-- where a node with a non-empty range starts, don't.
#guard problemOf three [imp (R 0 9) [R 7 9], imp (R 9 9) [R 13 13]] == none
-- The layout that the demo's inserted import has: an ImportFrom at byte 0 and its aliases at bytes
-- 1 and 2 of a script that starts with a comment, with the unlocated nodes at 0 too. Its position is
-- line 1, column 1.
def fromImport (r : SourceRange) (aliases : List SourceRange) : StrataPython.stmt SourceRange :=
  .ImportFrom r ⟨z, some ⟨z, "models"⟩⟩ ⟨z, aliases.toArray.map fun a => .mk_alias a ⟨z, "f"⟩ ⟨z, none⟩⟩
    ⟨z, some (.IntPos z ⟨z, 0⟩)⟩
def commented : Source := src "# demo\nx\n"
#guard problemOf commented [fromImport (R 0 0) [R 1 1, R 2 2], use (R 7 8) "x"] == none
#guard commented.position 0 0 == some { line := 1, col := 1, endLine := 1, endCol := 1 }
#guard problemOf three [imp (R 9 9) [R 9 9]] ==
  some "the tree doesn't match the source: two zero-width nodes are at byte 9"
#guard problemOf three [imp (R 0 9) [R 7 9], imp (R 7 7) [R 13 13]] ==
  some "the tree doesn't match the source: the node Import at bytes 7 to 7 is zero-width and starts where a node with a non-empty range starts"

-- The walk keeps a sequence of two million items off the stack.
def bigList (n : Nat) : StrataPython.stmt SourceRange :=
  .Expr z (.List z ⟨z, Array.replicate n (name z "a")⟩ (.Load z))
#guard (treeNodes #[bigList 2000000]).size == (treeNodes #[bigList 0]).size + 3 * 2000000

/-! ## Reading the tree -/

#guard (readTree "t.ion" "not ion".toUTF8).toOption.isNone
#guard (match readTree "t.ion" "not ion".toUTF8 with | .error e => e | .ok _ => "") == "t.ion is not an Ion file."

end StrataPython.Dyn.VerifyInputTest
