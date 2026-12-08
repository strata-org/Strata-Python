/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Proto.Attrs
public import StrataPython.Dyn.Sem.Mro

set_option autoImplicit false

/-!
# The MRO of a new class, and `type.mro`

Generic over the record: `c3Tail`, the MRO of a new class by C3 of its bases (`C3.mro`), with
CPython's `TypeError` when there is none; and `typeMro`, the built-in method `type.mro`, which
computes the same order from a class's bases.
-/

namespace StrataPython.Dyn.Sem.Builtins

open Proto

@[expose] public section

section
variable {m : Type → Type 1} {V : Type}

/-- Whether the member of `xs` at `i` is not `x`, by identity; `true` past the end. -/
def notIdenticalAt [PyPure m V] (x : V) (xs : Array V) (i : Nat) : m Bool :=
  match xs[i]? with
  | some y => do return (← PyPure.identical x y) != .yes
  | none => pure true

/-- `notIdenticalAt x xs i` when the record knows the identity of `x` and the member at `i`
without a request (`PyPure.identicalFast?`). -/
def notIdenticalFast (m : Type → Type 1) [PyPure m V] (x : V) (xs : Array V) (i : Nat) :
    Option Bool :=
  match xs[i]? with
  | some y => (PyPure.identicalFast? (m := m) x y).map (· != .yes)
  | none => some true

/-- The position of `x` in `xs`, by identity, searched by the record's `segFirstFalseIdxA`,
which takes the members whose identity it knows without a request with a loop (`indexOf_eq` at
the rule monad). -/
def indexOf [PyPure m V] (x : V) (xs : Array V) : m (Option Nat) :=
  PyPure.segFirstFalseIdxA (notIdenticalFast m x xs) (notIdenticalAt x xs) xs.size

/-- `indexOf x xs` when the record knows it without a request (`indexOf_of_fast` at the rule
monad): `indexOf`'s search, run in `Option` on `notIdenticalFast`.  It gives `none` when it
reaches, before `x`, a member whose identity with `x` the record doesn't know. -/
def indexOfFast? (m : Type → Type 1) [PyPure m V] (x : V) (xs : Array V) : Option (Option Nat) :=
  Strata.Dyn.firstFalseIdxM (notIdenticalFast m x xs) xs.size

/-- `c3Tail`'s step over the class `c` of a base's MRO, with the classes numbered so far `st.1` and
the numbers of the MRO's classes so far `st.2`, the last first: `c`'s number, a new one if `c` is
new. -/
def c3IdStep [PyPure m V] (st : Array V × List Nat) (c : V) : m (Array V × List Nat) := do
  let (classes, ids) := st
  match ← indexOf c classes with
  | some i => pure (classes, i :: ids)
  | none => pure (classes.push c, classes.size :: ids)

/-- The result of `c3IdStep` when the record knows `c`'s position without a request. -/
def c3IdFast (m : Type → Type 1) [PyPure m V] (st : Array V × List Nat) (c : V) :
    Option (Array V × List Nat) :=
  match indexOfFast? m c st.1 with
  | some (some i) => some (st.1, i :: st.2)
  | some none => some (st.1.push c, st.1.size :: st.2)
  | none => none

/-- `c3Tail`'s step over the base `b`, with the numbers of the bases so far `ids`, the last first:
`b`'s number among `classes`, or a gap if it isn't there. -/
def c3BaseIdStep [PyPure m V] (classes : Array V) (ids : List Nat) (b : V) : m (List Nat) := do
  let some i ← indexOf b classes | PyPure.gap "a base outside its own MRO"
  pure (i :: ids)

/-- The result of `c3BaseIdStep` when the record finds `b` among `classes` without a request; a
base that isn't there gaps, so that step is never fast. -/
def c3BaseIdFast (m : Type → Type 1) [PyPure m V] (classes : Array V) (ids : List Nat) (b : V) :
    Option (List Nat) :=
  match indexOfFast? m b classes with
  | some (some i) => some (i :: ids)
  | _ => none

/-- The MRO after the new class of a class with the bases `bases`, by C3 (`C3.mro`), with
CPython's `TypeError` when there is none.  The classes are numbered by identity for C3; the
record's fold takes the classes and the bases whose numbers it knows without a request with a loop
(`c3Ids_eq` and `c3BaseIds_eq` at the rule monad). -/
def c3Tail [PyReads m V] (bases : Array V) : m (Array V) := do
  -- One base needs no merge: its MRO, which starts with it (`C3.mro`).
  if let #[b] := bases then
    let some mro ← mroOf b | PyPure.gap "a base that is not a class"
    return mro
  let mut classes : Array V := #[]
  let mut baseMros : Array (List Nat) := #[]
  for b in bases do
    let some mro ← mroOf b | PyPure.gap "a base that is not a class"
    let (classes', idsRev) ← PyPure.segFoldA (c3IdFast m) c3IdStep (classes, []) mro.toList
    classes := classes'
    baseMros := baseMros.push idsRev.reverse
  let baseIdsRev ← PyPure.segFoldA (c3BaseIdFast m classes) (c3BaseIdStep classes) []
    bases.toList
  let baseIds := baseIdsRev.reverse.toArray
  -- The new class is the number after every other class.
  let self := classes.size
  let mroOfId (i : Nat) : List Nat := (baseIds.zip baseMros).findSome? (fun (b, ms) =>
    if b == i then some ms else none) |>.getD [i]
  match C3.mro self baseIds.toList mroOfId with
  | .ok ids => pure ((ids.drop 1).filterMap (classes[·]?)).toArray
  | .error err =>
    let mut names := #[]
    for c in classes do names := names.push (← classNameOf c)
    match err.message (fun i => names[i]?) with
    | some msg => raiseBuiltin "TypeError" msg
    | none => PyPure.gap "an MRO error whose message cuts a character"

/-- **`type.mro(cls)`**, CPython's `mro_implementation`: a new list of the class `cls` and C3 of
its bases (`c3Tail`, with its `TypeError`), or the MRO of a built-in type. For a class object, it
reads the bases, as CPython does, not the stored MRO. A call with arguments stops with a gap: CPython names the method by
the form of the call ("B.mro() takes no arguments (1 given)", but "type.mro() ..." through the
descriptor), which the body can't see. -/
def typeMro [PyReads m V] (self args kwargs : V) : m V := do
  if !(← tupleItems args).isEmpty || (← PyReads.dictLen kwargs) > 0 then
    PyPure.gap "the message of a wrong call of type.mro depends on how it is called"
  if let some cd ← classData? self then
    PyPure.allocList (#[self] ++ (← c3Tail cd.bases))
  else
    let some mro ← mroOf self | PyPure.modelInvariant "type.mro on a value that is not a class"
    PyPure.allocList mro

end
