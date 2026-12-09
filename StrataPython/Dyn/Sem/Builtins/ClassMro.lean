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

Generic over the record:
* `c3Order`, the MRO of a new class by C3 of its bases (`C3.mro`), and `c3Tail`, which raises
  CPython's `TypeError` when there is none (`c3Raise`), or stops with a gap when a metaclass's own
  hooks may build its message (`c3HooksGap`);
* `ownMro?`, `customMro` and `mroRebindGap`, the steps of a class whose metaclass has its own
  `mro()`: the call, CPython's checks of its result, Dyn's acceptance of it (`acceptMro`), and the
  gap when binding the metaclass's `mro` again runs code;
* `typeMro`, the built-in method `type.mro`, which computes C3's order from a class's bases.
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

/-- `c3Order`'s step over the class `c` of a base's MRO, with the classes numbered so far `st.1` and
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

/-- `c3Order`'s step over the base `b`, with the numbers of the bases so far `ids`, the last first:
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

/-- Why C3 gives no MRO for some bases: its error, over the classes that it numbers by their
positions in `classes`. -/
structure C3Failure (V : Type) where
  err : C3.Error Nat
  classes : Array V

/-- The MRO after the new class of a class with the bases `bases`, by C3 (`C3.mro`), or why there
is none.  The classes are numbered by identity for C3; the record's fold takes the classes and the
bases whose numbers it knows without a request with a loop (`c3Ids_eq` and `c3BaseIds_eq` at the
rule monad). -/
def c3Order [PyReads m V] (bases : Array V) : m (Except (C3Failure V) (Array V)) := do
  -- One base needs no merge: its MRO, which starts with it (`C3.mro`).
  if let #[b] := bases then
    let some mro ← mroRawOf b | PyPure.gap "a base that is not a class"
    return .ok mro
  let mut classes : Array V := #[]
  let mut baseMros : Array (List Nat) := #[]
  for b in bases do
    let some mro ← mroRawOf b | PyPure.gap "a base that is not a class"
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
  | .ok ids => pure (.ok ((ids.drop 1).filterMap (classes[·]?)).toArray)
  | .error err => pure (.error { err, classes })

/-- A gap when a metaclass's own hooks may build the message of C3's `TypeError` for `f`:
`set_mro_error` puts each head into a dict (the metaclass's `__hash__`), and it and
`check_duplicates` read the `__name__` of each class that they name through `class_name` (the
metaclass's `__getattribute__` and its `__name__` entry). Any of these entries other than `type`'s
or `object`'s own entry of that name gaps. A `__getattr__` runs only when that read raises
`AttributeError`, which neither `type`'s entries nor `object.__getattribute__` do, and an `__eq__`
only on equal hashes, which distinct classes have only through a `__hash__` that gaps already. -/
def c3HooksGap [PyReads m V] (f : C3Failure V) : m Unit := do
  let (named, hashed) := match f.err with
    | .duplicate b => ([b], false)
    | .inconsistent heads => (heads, true)
  let hooks := ["__getattribute__", "__name__"] ++ (if hashed then ["__hash__"] else [])
  for i in named do
    let some k := f.classes[i]? | PyPure.modelInvariant "a C3 error that names an unknown class"
    let mk ← PyReads.classOf k
    for n in hooks do
      let some d ← lookupType mk n | continue
      let foreign : Bool := match ← PyPure.immView d with
        | some (.descr b n' _) => !((b == .type || b == .object) && n' == n)
        | _ => true
      if foreign then
        PyPure.gap "an MRO error whose message a metaclass's own hooks may change is not modelled yet"

/-- CPython's `TypeError` for C3's failure `f`, or a gap when a metaclass's own hooks may build its
message (`c3HooksGap`). -/
def c3Raise [PyReads m V] {α : Type} (f : C3Failure V) : m α := do
  c3HooksGap f
  let mut names := #[]
  for c in f.classes do names := names.push (← classNameOf c)
  match f.err.message (fun i => names[i]?) with
  | some msg => raiseBuiltin "TypeError" msg
  | none => PyPure.gap "an MRO error whose message cuts a character"

/-- The MRO after the new class of a class with the bases `bases`, by C3 (`c3Order`), with
CPython's `TypeError` when there is none. -/
def c3Tail [PyReads m V] (bases : Array V) : m (Array V) := do
  match ← c3Order bases with
  | .ok t => pure t
  | .error f => c3Raise f

/-- The entry `mro` of the metaclass `mcls`, as `_PyType_Lookup` finds it along the metaclass's
MRO, when it is not `type.mro`; `none` when it is, since then the class gets C3's order. -/
def ownMro? [PyReads m V] (mcls : V) : m (Option V) := do
  let some f ← lookupType mcls "mro" | return none
  if (← PyPure.immView f) matches some (.descr .type "mro" _) then return none
  return some f

/-- **Dyn's acceptance of the `mro()` result `items`** of the class `cls`, after CPython's checks,
where `c3` is C3's order after the class. CPython accepts every result that its checks pass; each
rule here that fails is a gap:
1. the result starts with `cls`;
2. the rest holds exactly `c3`'s classes, each once;
3. its built-in types, classes with slots of their own and C types that a piece makes keep their
   order in `c3`, since Dyn derives the instances' layout from them;
4. each class comes before each of its bases that is not a built-in type, since a write of a
   special name to a class then changes nothing that a lookup by name sees in a subclass.
The result is the MRO after `cls`: `.c3 c3` when it is C3's order, `.custom` otherwise. -/
def acceptMro [PyReads m V] (cls : V) (items c3 : Array V) : m (ClassMro V) := do
  let some first := items[0]? | PyPure.modelInvariant "an empty mro() result after its checks"
  if (← PyPure.identical first cls) != .yes then
    PyPure.gap "an mro() result that doesn't start with the class is not modelled yet"
  let tail := items.extract 1 items.size
  -- C3's order meets rules 2 to 4: it holds C3's classes once each, and C3 keeps the order of each
  -- base's MRO, which meets rule 4 itself. This test takes a step per class, where the rules below
  -- take one per pair of classes.
  if tail.size == c3.size then
    if ← (tail.zip c3).allM fun (a, b) => return (← PyPure.identical a b) == .yes then
      return .c3 c3
  -- Another running `__bases__` write may give a class of the result its old bases back, which
  -- rule 4 would then not hold for.
  let own := match ← classData? cls with
    | some cd => cd.basesWrite
    | none => none
  for x in tail do
    if let some { basesWrite := some r, .. } ← classData? x then
      let mine ← match own with
        | some o => isOp r o
        | none => pure false
      if !mine then
        PyPure.gap "an mro() result that reorders classes during a __bases__ write of another class is not modelled yet"
  let other : m Unit := PyPure.gap "an mro() result with other classes than C3's is not modelled yet"
  if tail.size != c3.size then other
  let mut seen : Array Bool := Array.replicate c3.size false
  for x in tail do
    let some i ← indexOf x c3 | other
    if seen[i]? == some true then other
    seen := seen.modify i fun _ => true
  let fixed (c : V) : m Bool := do
    if (← PyPure.immView c) matches some (.builtin _) then return true
    match ← classData? c with
    | some cd => pure (!cd.slots.isEmpty || cd.cType)
    | none => pure false
  let fr ← tail.filterM fixed
  let fm ← c3.filterM fixed
  for (a, b) in fr.zip fm do
    if (← PyPure.identical a b) != .yes then
      PyPure.gap "an mro() result that reorders built-in types or classes with slots is not modelled yet"
  for h : p in [:items.size] do
    if let some cd ← classData? items[p] then
      for b in cd.bases do
        if !((← PyPure.immView b) matches some (.builtin _)) then
          match ← indexOf b items with
          | some q =>
            if q ≤ p then
              PyPure.gap "an mro() result that puts a class before one of its subclasses is not modelled yet"
          | none =>
            PyPure.gap "an mro() result without a base of one of its classes, which a running __bases__ write leaves until it recomputes the class, is not modelled yet"
  return .custom tail

/-- **The `mro()` of the class `cls`** whose metaclass `mcls` has its own `mro` entry `f`
(`ownMro?`), where `c3` is C3's order after the class: `f` bound and called once, as
`mro_invoke` calls it; then CPython's checks of the result, each a `TypeError` (`PySequence_Tuple`,
the empty result, `mro_check`); then Dyn's acceptance (`acceptMro`). The result is the MRO after
`cls`: `.c3` when it is C3's order, `.custom` otherwise. Nothing is written: the caller installs
the MRO, or marks the class failed when this raises. -/
def customMro [PyCalls m V] (f cls mcls : V) (c3 : Array V) : m (ClassMro V) := do
  let r ← callFound "mro" f cls mcls #[] (← PyPure.allocDict)
  -- `PySequence_Tuple`, which `tuple(r)` runs.
  let t ← callN dispatchDepth (PyPure.imm (m := m) (.builtin .tuple))
    (PyPure.imm (m := m) (.tuple #[r])) (← PyPure.allocDict)
  let items ← tupleItems t
  if items.isEmpty then raiseBuiltin "TypeError" "type MRO must not be empty"
  -- CPython's `%.500s` cuts a name at 500 bytes.
  let shown (s : String) : m String :=
    if s.utf8ByteSize ≤ 500 then pure s
    else PyPure.gap "an mro() error that cuts a class name is not modelled yet"
  let solid ← solidBaseOf cls
  for x in items do
    if !(← isType x) then
      raiseBuiltin "TypeError" s!"mro() returned a non-class ('{← shown (← tpNameOf (← PyReads.classOf x))}')"
    if !(← isSubtypeChain solid (← solidBaseOf x)) then
      raiseBuiltin "TypeError" s!"mro() returned base with unsuitable layout ('{← shown (← tpNameOf x)}')"
  acceptMro cls items c3

/-- The gap after a custom MRO's install when binding the metaclass `mcls`'s `mro` entry runs code
(`bindCallsCodeN`): CPython's `type_mro_modified` looks the entry up and binds it twice then, and
drops an exception of the first binding. -/
def mroRebindGap [PyReads m V] (mcls : V) : m Unit := do
  let some f ← lookupType mcls "mro" | return
  if ← bindCallsCodeN dispatchDepth f then
    PyPure.gap "a metaclass's mro whose __get__ runs Python code is not modelled yet"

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
