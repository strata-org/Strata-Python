/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataPython.Dyn.Sem.DictLookup
import StrataDyn.DSL.Elab
-- The kernel unfolds `String.toUTF8`, for the hash of a `str` key, and the `Array` functions of
-- `Value.beq`, for a tuple key; their modules don't expose them.
import all Init.Data.String.Defs
import all Init.Data.Array.Basic
-- The `#guard`s below run as compiled code.
meta import StrataPython.Dyn.Sem.DictLookup
-- For the check of the swaps.
meta import Lean.Compiler.CSimpAttr

set_option autoImplicit false

/-!
# The reads of dict and set tables, in the kernel and in compiled code

Each read of a table's indexes and groups is defined as a scan of its entries, which the kernel
reduces, and compiled code reads the maps instead (`@[csimp]`).  For each table below, built by
inserts and deletions, an `example` leaves the reads to the kernel alone (`dyn_kernel_rfl`), and
the `#guard` after it checks that compiled code gives the same answers.  The scans and the maps
give the same answers, so the `#guard`s pass whichever compiled code runs; the last check is that
each scan is swapped for its map read.
-/

namespace StrataPython.Dyn.Sem.DictKernelTest

open StrataPython.Dyn.Sem

/-! ## A dict with one `str` key -/

/-- The hash of the `str` `"Limit"`, which the kernel computes from its UTF-8 bytes. -/
def limitHash : Hash := strHash (.ofString "Limit")

/-- `{"Limit": 100}`. -/
def limit : DictTable :=
  DictTable.empty.insertNew ⟨limitHash, .ofString "Limit", .builtin⟩ (.int 100)

/-- The positions of the key's hash and of another hash, of an object and of a tuple key. -/
def limitPositions : List (Array Nat) :=
  [limit.positions limitHash, limit.positions (.exact 0), limit.objPositions 0,
    limit.userImmPositions (.tuple #[.obj 0])]

example : limitPositions = [#[0], #[], #[], #[]] := by dyn_kernel_rfl
#guard limitPositions == [#[0], #[], #[], #[]]

/-- The numbers of groups: of the other symbolic hashes among the keys of class `symHash` (none:
the only key is built-in), of exact hashes, and of those that a built-in probe of the key's hash
and a probe of class `user` meet. -/
def limitCounts : List Nat :=
  [limit.rareGroupCount .otherSymbolic .symHash, limit.kindGroupCount .exact,
    limit.collisionGroups .builtin limitHash .otherSymbolic,
    limit.collisionGroups .user (.exact 5) .otherSymbolic]

example : limitCounts = [0, 0, 0, 1] := by dyn_kernel_rfl
#guard limitCounts == [0, 0, 0, 1]

/-! ## A dict with every kind of key -/

/-- The object `3`, of a user class, whose hash is its address. -/
def obj3 : DictEntry := ⟨.symbolic (.addr 3), .obj 3, .user⟩

/-- A `symHash` value whose hash is the address of the object `3`. -/
def sym3 : DictEntry := ⟨.symbolic (.addr 3), .symHash (.addr 3), .symHash⟩

/-- A dict with the keys `1` (hash 1), the object `6` of a user class (hash 7), `7` (hash 7),
`obj3`, `sym3`, and a tuple that holds the object `8` (hash 9). -/
def mixed : DictTable :=
  [(⟨.exact 1, .int 1, .builtin⟩ : DictEntry), ⟨.exact 7, .obj 6, .user⟩,
    ⟨.exact 7, .int 7, .builtin⟩, obj3, sym3, ⟨.exact 9, .tuple #[.obj 8], .user⟩].foldl
    (init := DictTable.empty) fun t e => t.insertNew e .none

/-- The positions of two shared hashes, before and after the object `6` is deleted; of the
objects `6` and `3`, and `8`, which only the tuple holds; and of the tuple. -/
def mixedPositions : List (Array Nat) :=
  [mixed.positions (.exact 7), mixed.positions (.symbolic (.addr 3)),
    (mixed.deleteAt 1).positions (.exact 7), mixed.objPositions 6,
    (mixed.deleteAt 1).objPositions 6, mixed.objPositions 3, mixed.objPositions 8,
    mixed.userImmPositions (.tuple #[.obj 8])]

example : mixedPositions = [#[1, 2], #[3, 4], #[2], #[1], #[], #[3], #[], #[5]] := by
  dyn_kernel_rfl
#guard mixedPositions == [#[1, 2], #[3, 4], #[2], #[1], #[], #[3], #[], #[5]]

/-- The numbers of groups by hash kind and rare class, one after the object `6` is deleted, and by
hash kind; then of the groups that probes meet: a probe of class `user` meets every other exact
hash, and a built-in one the hashes of the `symHash` and `user` groups, the address `3` once
although both classes hold it, and not at all when the probe has that hash. -/
def mixedCounts : List Nat :=
  [mixed.rareGroupCount .addr .symHash, mixed.rareGroupCount .exact .user,
    mixed.rareGroupCount .addr .user, (mixed.deleteAt 1).rareGroupCount .exact .user,
    mixed.kindGroupCount .exact, mixed.kindGroupCount .addr,
    mixed.collisionGroups .user (.exact 1) .exact,
    mixed.collisionGroups .builtin (.exact 1) .exact,
    mixed.collisionGroups .builtin (.exact 1) .addr,
    mixed.collisionGroups .builtin (.symbolic (.addr 3)) .addr]

example : mixedCounts = [1, 2, 1, 1, 3, 1, 2, 2, 1, 0] := by dyn_kernel_rfl
#guard mixedCounts == [1, 2, 1, 1, 3, 1, 2, 2, 1, 0]

/-! ## A set -/

/-- `t` with the new member `key`, of hash `h` and class `c`. -/
def add (t : SetTable) (h : Hash) (key : Value) (c : KeyClass) : SetTable :=
  match t.search h with
  | some s => t.addNew s h key c
  | none => t

/-- A set with the members `1`, `7`, and the objects `6` (hash 7) and `9` (hash 9) of a user
class.  Its hashes are exact: a symbolic one is placed by `hash` of its source, which reaches the
opaque `mixHash`. -/
def members : SetTable :=
  add (add (add (add .empty (.exact 1) (.int 1) .builtin) (.exact 7) (.int 7) .builtin) (.exact 7)
    (.obj 6) .user) (.exact 9) (.obj 9) .user

/-- The numbers of groups by hash kind and rare class (none of class `symHash`), one after the
object `6`, in slot 4, is discarded, and by hash kind; then of the groups that a built-in probe of
hash 1 and a probe of class `user` meet. -/
def memberCounts : List Nat :=
  [members.rareGroupCount .exact .symHash, members.rareGroupCount .exact .user,
    (members.discardAt 4).rareGroupCount .exact .user, members.kindGroupCount .exact,
    collisionCount members.groups members.kindGroups .builtin (.exact 1) .exact,
    collisionCount members.groups members.kindGroups .user (.exact 1) .exact]

example : memberCounts = [0, 2, 1, 3, 2, 2] := by dyn_kernel_rfl
#guard memberCounts == [0, 2, 1, 3, 2, 2]

/-! ## Compiled code reads the maps -/

open Lean in
run_meta do
  for (scan, fast) in [(``Index.positions, ``Index.positionsFast),
      (``Groups.count, ``Groups.countFast), (``collisionCount, ``collisionCountFast)] do
    let swapped ← Compiler.CSimp.replaceConstant? (← getEnv) (mkConst scan)
    unless swapped.any (·.isConstOf fast) do
      throwError "compiled code runs {scan}, not {fast}"

end StrataPython.Dyn.Sem.DictKernelTest
