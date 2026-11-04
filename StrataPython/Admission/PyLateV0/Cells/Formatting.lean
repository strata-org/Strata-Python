/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
When formatting or comparing a value may raise: an int with too many digits for `str`, and a
container nested so deeply that `str`, `repr` or `==` reaches CPython's recursion limit.
-/
module

public import StrataPython.Admission.PyLateV0.Cells.State

@[expose] public section

namespace StrataPython.Admission.PyLateV0

/-- CPython 3.12's default limit on the digits of an int that `str` converts
(`sys.get_int_max_str_digits()`): a longer int raises ValueError. -/
def intMaxStrDigits : Nat := 4300

/-- Whether `v` may be an int that `str`, `repr`, `print` or an f-string refuses to convert,
because it has more than `intMaxStrDigits` digits. An int that is one of known literals isn't,
unless a literal is that long; any other int may be. -/
def AbsVal.mayExceedDigitLimit (v : AbsVal) : Bool :=
  v.tags.contains .tint &&
    (v.litsOpen.contains .tint || v.lits.any fun
      | .lint i => i.natAbs ≥ 10 ^ intMaxStrDigits
      | _ => false)

/-- A nesting depth well below the one at which formatting or comparing a container reaches
CPython's recursion limit. CPython 3.12 counts each level of `str`, `repr` and `==` of a container
against its C recursion limit (`str` of a list nested 8000 deep works, 10000 deep raises), and a
program's own calls don't count against it. -/
def safeNestingDepth : Nat := 100

/-- The cells that formatting or comparing an object visits: the elements of a list, a set or a
tuple, the keys and values of a dict, the fields of a dataclass, and the dict of a view. -/
def CellSelector.formatted : CellSelector → Bool
  | .elem | .dictKeys | .dictValues | .literalKey _ | .tupleSlot _ | .field _
  | .dictViewSource => true
  | _ => false

/-- Whether `v` may hold objects whose nesting the state doesn't know: an unknown value, e.g. an
element of a root function's parameter annotated `list`, which may be anything the caller
passes; or a container or an object tag with no location of its own. `reduce` drops such a tag,
so only values that were never reduced have one, and `tany` is the case that matters. A range
or a generator holds no formatted cells, so its tag doesn't count. -/
def AbsVal.mayNestUnknown (v : AbsVal) : Bool :=
  Tag.tany ∈ v.tags || v.tags.any fun t =>
    t.isRef && t != .trange && t != .tgen && !v.locs.any (·.cls.tag == t)

/-- The height of `l` in `children`: the length of its longest chain of children, or `none` when
the chain reaches a location of `path` (a cycle), a location of `unknown` (one whose nesting the
state doesn't know), or `fuel` levels. The state holds the heights already computed, so each
location is visited once. -/
def nestingHeight (children : Std.HashMap Loc (List Loc)) (unknown : Std.HashSet Loc) :
    Nat → List Loc → Loc → StateM (Std.HashMap Loc Nat) (Option Nat)
  | 0, _, _ => pure none
  | fuel + 1, path, l => do
    if unknown.contains l then return none
    if let some h := (← get).get? l then return some h
    let mut height := 0
    for c in children.getD l [] do
      if path.contains c then return none
      match ← nestingHeight children unknown fuel (c :: path) c with
      | none => return none
      | some h => height := max height (h + 1)
    modify (·.insert l height)
    pure (some height)

/-- Whether formatting or comparing `v` may nest deeper than `safeNestingDepth`, e.g. a list built
by `x = [x]` in a loop. That is the case when the objects that `v` reaches through its formatted
cells form a cycle in the abstract heap, or a chain longer than `safeNestingDepth`, or when `v`
or a formatted cell it reaches may hold objects of unknown nesting (`AbsVal.mayNestUnknown`). -/
def AState.mayNestDeeply (st : AState) (v : AbsVal) : Bool :=
  if v.mayNestUnknown then true else
  if v.locs.isEmpty then false else
  let (children, unknown) := st.heap.fold
    (init := (({} : Std.HashMap Loc (List Loc)), ({} : Std.HashSet Loc))) fun (acc, unknown) key cell =>
      if !key.2.formatted then (acc, unknown) else
      let unknown := if cell.mayNestUnknown then unknown.insert key.1 else unknown
      if cell.locs.isEmpty then (acc, unknown)
      else (acc.insert key.1 (cell.locs ++ acc.getD key.1 []), unknown)
  let heights :=
    (v.locs.mapM fun l => nestingHeight children unknown safeNestingDepth [l] l).run' {}
  heights.any fun h => h.all (· ≥ safeNestingDepth)

/-- Whether formatting `v` may convert an int with too many digits (`AbsVal.mayExceedDigitLimit`):
`v` itself, or a value that `v` reaches through its formatted cells, e.g. `[10 ** 5000]`. -/
def AState.mayFormatHugeInt (st : AState) (v : AbsVal) : Bool := Id.run do
  if v.mayExceedDigitLimit then return true
  if v.locs.isEmpty then return false
  let cells : Std.HashMap Loc (List AbsVal) := st.heap.fold (init := {}) fun acc key cell =>
    if key.2.formatted then acc.insert key.1 (cell :: acc.getD key.1 []) else acc
  let mut seen : Std.HashSet Loc := {}
  let mut todo := v.locs
  -- Each round visits a location or drops one already seen, and each location adds its
  -- children once, so the rounds are bounded by the locations plus the cells' locations.
  let bound := cells.fold (init := cells.size + v.locs.length + 1) fun n _ cs =>
    n + cs.foldl (· + ·.locs.length) 0
  for _ in [0:bound] do
    match todo with
    | [] => return false
    | l :: rest =>
      todo := rest
      if seen.contains l then continue
      seen := seen.insert l
      for cell in cells.getD l [] do
        if cell.mayExceedDigitLimit then return true
        todo := cell.locs ++ todo
  return !todo.isEmpty

end StrataPython.Admission.PyLateV0
