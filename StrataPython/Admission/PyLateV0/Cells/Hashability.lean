/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Whether a value may be unhashable, decided from its tags, the program's classes and the heap.
Every place that hashes a value asks this one function: the checks at key and element positions,
the plans' `hashable` condition, and the `Hashable` argument contract.
-/
module

public import StrataPython.Admission.PyLateV0.Cells.State
public import StrataPython.Admission.PyLateV0.Syntax.ClassTable
public import StrataPython.Admission.PyLateV0.Cells.Formatting

@[expose] public section

namespace StrataPython.Admission.PyLateV0

/-- How CPython hashes an instance of a program class. -/
inductive HashKind
  /-- `object.__hash__`, by identity. -/
  | identity
  /-- The `__hash__` that `@dataclass(frozen=True)` generates: the hash of the tuple of these
  fields. -/
  | fields (fields : List FieldDecl)
  /-- A program `__hash__`, found on the class's MRO at `owner`. -/
  | hook (owner : String) (function : FuncDef)
  /-- A builtin base that sets `__hash__ = None`, e.g. `class L(list)`. -/
  | unhashable
  /-- A shape that PyLate v0 doesn't model: an `__eq__` without a `__hash__`, or a dataclass that
  isn't the class itself or isn't the only dataclass on the MRO. -/
  | unknown

/-- How CPython hashes an instance of `className`, given how to look up a program class and
resolve a method on its MRO. A name that isn't a program class is a builtin exception class,
which hashes by identity. -/
def hashKindWith {m : Type → Type} [Monad m] (classInfo : String → m (Option ClassInfo))
    (resolveMethod : String → String → m (Option (String × FuncDef)))
    (className : String) : m HashKind := do
  if let some (owner, function) ← resolveMethod className "__hash__" then
    return .hook owner function
  if (← resolveMethod className "__eq__").isSome then return .unknown
  match ← classInfo className with
  | none => pure .identity
  | some info =>
    if info.fullMro.any (["list", "dict", "set", "bytearray"].contains ·) then
      return .unhashable
    let dataclasses ← info.mro.filterM fun c => do
      pure ((← classInfo c).any (·.isDataclass))
    match dataclasses with
    | [] => pure .identity
    | [c] => pure (if c == className then .fields info.fields else .unknown)
    | _ => pure .unknown

/-- `hashKindWith` on the program's class table. -/
def hashKind (classes : ClassTable) (className : String) : HashKind :=
  Id.run <| hashKindWith (fun c => pure (classes.getCls? c))
    (fun c m => pure (resolveMethod classes c m)) className

/-- The tags of `v` whose hash or key comparison recurses into the value's parts, in C or in
generated code:
- a tuple or a frozenset. Hashing one doesn't raise, but the comparison that a dict or set lookup
  makes on a hash collision does, e.g. `d[a]` when `d` already has a key equal to a deep tuple `a`;
- an instance of a frozen dataclass, whose generated `__hash__` hashes the tuple of its fields, so
  that hashing a chain built by `n = N(n)` raises RecursionError with no equal key. An instance
  of a class whose hash PyLate v0 doesn't model (`HashKind.unknown`), e.g. a subclass of a frozen
  dataclass, which inherits that `__hash__`, counts too, and so does an instance of a class with
  its own `__hash__` (`HashKind.hook`);
- a value of unknown type, which may be any of these.
An object that hashes and compares by identity doesn't recurse. -/
def keyNestingTags (classes : ClassTable) (v : AbsVal) : List Tag :=
  v.tags.filter fun
    | .ttuple | .tset | .tany => true
    | .tobj c => match hashKind classes c with
      | .identity | .unhashable => false
      | .fields _ | .hook .. | .unknown => true
    | _ => false

/-- Whether hashing `v`, or looking it up as a dict key or a set element, may recurse too deeply
(`keyNestingTags`, `AState.mayNestDeeply`). -/
def AState.mayNestDeeplyAsKey (st : AState) (classes : ClassTable) (v : AbsVal) : Bool :=
  st.mayNestDeeply (v.restrictTags (keyNestingTags classes v))

/-- Whether `v` may be unhashable (`.1`) and whether it may be hashable (`.2`).
- A list, a dict, a set, a `dict_keys` and a `dict_items` are unhashable. A `dict_values` hashes
  by identity.
- An unknown value may be either.
- A tuple is unhashable when an element may be, e.g. `(1, [2])`. An instance of a frozen dataclass
  is unhashable when a field may be, e.g. a `list` field.
- `fuel` bounds the nesting. A tuple or a dataclass instance beyond the fuel, or without a known
  location, may be either. So may an instance of a class with its own `__hash__`. -/
def AState.hashability (st : AState) (classes : ClassTable) : Nat → AbsVal → Bool × Bool
  | fuel, v =>
    -- Elements are joined, so a mix of hashable and unhashable elements gives both answers.
    let nested (cls : LocCls) (cells : Loc → List CellSelector) : Bool × Bool :=
      match fuel with
      | 0 => (true, true)
      | fuel + 1 =>
        let locations := v.locs.filter (·.cls == cls)
        if locations.isEmpty then (true, true) else
        let elements := locations.foldl (fun acc l =>
          (cells l).foldl (fun acc f => acc.join (st.heapGet l f)) acc) AbsVal.bot
        if elements.isBot then (false, true) else st.hashability classes fuel elements
    v.tags.foldl (fun (unhashable, hashable) tag =>
      let (u, h) : Bool × Bool := match tag with
        | .tlist | .tdict | .tset | .tdictkeys | .tdictitems => (true, false)
        | .tany => (true, true)
        | .ttuple => nested .tuple fun _ => [.elem]
        | .tobj c =>
          match hashKind classes c with
          | .identity => (false, true)
          | .unhashable => (true, false)
          | .hook .. | .unknown => (true, true)
          | .fields fs => nested (.obj c) fun _ => fs.map (.field ·.name)
        | _ => (false, true)
      (unhashable || u, hashable || h)) (false, false)

end StrataPython.Admission.PyLateV0
