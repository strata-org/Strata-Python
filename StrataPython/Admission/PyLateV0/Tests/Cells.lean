/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Tests of the questions the cell layer answers about a value: whether hashing it may fail
(`AState.hashability`), and whether formatting it may meet an int with too many digits or a
deep nesting (`AState.mayFormatHugeInt`, `AState.mayNestDeeply`), also as a key
(`AState.mayNestDeeplyAsKey`).
-/
module

public import StrataPython.Admission.PyLateV0.Cells.Hashability
public import StrataPython.Admission.PyLateV0.Cells.Formatting
-- `#guard` evaluates its check at compile time.
public meta import StrataPython.Admission.PyLateV0.Cells.Hashability
public meta import StrataPython.Admission.PyLateV0.Cells.Formatting

@[expose] public section

namespace StrataPython.Admission.PyLateV0.Tests.Cells

open StrataPython.Admission.PyLateV0

def tupleAt : Loc := ⟨1, .tuple, true⟩
def listAt : Loc := ⟨2, .list, true⟩
def pointAt : Loc := ⟨3, .obj "P", true⟩

/-- A state where the tuple at `tupleAt` holds `element`. -/
def tupleOf (element : AbsVal) : AState := AState.empty.heapSet tupleAt .elem element

/-- A table with one frozen dataclass `P` that has the field `xs`. -/
def frozenPoint : ClassTable :=
  [("P", { name := "P", bases := [], mro := ["P"], fullMro := ["P", "object"], layout := ["xs"],
           ownLayout := ["xs"], ownMethods := [], isExc := false, isDataclass := true,
           isTypedDict := false, fields := [{ name := "xs" }], total := true })]

-- A list, a dict and a set, and the keys and items views, are unhashable.
#guard AState.empty.hashability [] 4 (V [.tlist]) == (true, false)
#guard AState.empty.hashability [] 4 (V [.tdictkeys]) == (true, false)
#guard AState.empty.hashability [] 4 (V [.tdictitems]) == (true, false)
-- A values view and an int hash.
#guard AState.empty.hashability [] 4 (V [.tdictvalues]) == (false, true)
#guard AState.empty.hashability [] 4 (V [.tint]) == (false, true)
-- A tuple is as hashable as its elements: `(1,)` hashes, `([1],)` doesn't.
#guard (tupleOf (V [.tint])).hashability [] 4 (V [.ttuple] [tupleAt]) == (false, true)
#guard (tupleOf (V [.tlist] [listAt])).hashability [] 4 (V [.ttuple] [tupleAt]) == (true, false)
-- A tuple without a known location, or beyond the fuel, may be either.
#guard AState.empty.hashability [] 4 (V [.ttuple]) == (true, true)
#guard (tupleOf (V [.tint])).hashability [] 0 (V [.ttuple] [tupleAt]) == (true, true)
-- An instance of a frozen dataclass is as hashable as its fields; one of a plain class hashes by
-- identity.
#guard (AState.empty.heapSet pointAt (.field "xs") (V [.tlist] [listAt])).hashability frozenPoint 4
  (V [.tobj "P"] [pointAt]) == (true, false)
#guard (AState.empty.heapSet pointAt (.field "xs") (V [.tint])).hashability frozenPoint 4
  (V [.tobj "P"] [pointAt]) == (false, true)
#guard AState.empty.hashability [] 4 (V [.tobj "Q"]) == (false, true)

-- An int that is a known small literal formats; an int that isn't known may have too many digits,
-- also inside a list.
#guard !AState.empty.mayFormatHugeInt (litV (.lint 5))
#guard AState.empty.mayFormatHugeInt (V [.tint])
#guard (AState.empty.heapSet listAt .elem (V [.tint])).mayFormatHugeInt (V [.tlist] [listAt])
#guard !(AState.empty.heapSet listAt .elem (litV (.lint 5))).mayFormatHugeInt (V [.tlist] [listAt])

-- A list that holds itself, as `x = [x]` in a loop leaves it, may nest deeply; a list of ints
-- doesn't.
#guard (AState.empty.heapSet listAt .elem (V [.tlist] [listAt])).mayNestDeeply
  (V [.tlist] [listAt])
#guard !(AState.empty.heapSet listAt .elem (V [.tint])).mayNestDeeply (V [.tlist] [listAt])

/-- A class `L(list)`, whose instances are unhashable, and a class `E` with its own `__eq__` and
no `__hash__`, which PyLate v0 doesn't model. -/
def otherClasses : ClassTable :=
  [("L", { name := "L", bases := ["list"], mro := ["L"], fullMro := ["L", "list", "object"],
           layout := [], ownLayout := [], ownMethods := [], isExc := false, isDataclass := false,
           isTypedDict := false, fields := [], total := true }),
   ("E", { name := "E", bases := [], mro := ["E"], fullMro := ["E", "object"], layout := [],
           ownLayout := [], ownMethods := [("__eq__", default)], isExc := false,
           isDataclass := false, isTypedDict := false, fields := [], total := true })]

#guard match hashKind otherClasses "L" with | .unhashable => true | _ => false
#guard match hashKind otherClasses "E" with | .unknown => true | _ => false
#guard AState.empty.hashability otherClasses 4 (V [.tobj "L"]) == (true, false)
#guard AState.empty.hashability otherClasses 4 (V [.tobj "E"]) == (true, true)

/-- A chain of `n + 1` lists without a cycle: the list at site `i` holds the list at site `i + 1`. -/
def chainAt (i : Nat) : Loc := ⟨NodeId.root.child i, .list, true⟩

def chain (n : Nat) : AState :=
  (List.range n).foldl (fun (st : AState) i =>
    st.heapSet (chainAt i) .elem (V [.tlist] [chainAt (i + 1)])) AState.empty

-- A chain longer than `safeNestingDepth` may nest deeply although it has no cycle; a short one
-- doesn't.
#guard (chain 150).mayNestDeeply (V [.tlist] [chainAt 0])
#guard !(chain 50).mayNestDeeply (V [.tlist] [chainAt 0])

/-- A tuple at site 200 that holds itself, as `u = (u,)` in a loop leaves it, and an object at
site 201 whose field holds itself. -/
def deepTupleAt : Loc := ⟨NodeId.root.child 200, .tuple, true⟩
def objectAt : Loc := ⟨NodeId.root.child 201, .obj "Node", true⟩

-- A deep tuple may nest deeply as a key; a deep list (unhashable) and an object (compared by
-- identity) don't, and neither does a value with no location.
#guard (AState.empty.heapSet deepTupleAt (.tupleSlot 0)
  (V [.ttuple] [deepTupleAt])).mayNestDeeplyAsKey [] (V [.ttuple] [deepTupleAt])
#guard !(AState.empty.heapSet listAt .elem (V [.tlist] [listAt])).mayNestDeeplyAsKey []
  (V [.tlist] [listAt])
#guard !(AState.empty.heapSet objectAt (.field "next")
  (V [.tobj "Node"] [objectAt])).mayNestDeeplyAsKey [] (V [.tobj "Node"] [objectAt])
#guard !AState.empty.mayNestDeeplyAsKey [] (V [.tint])

/-- A frozen dataclass `N` with one field `nxt`, whose generated `__hash__` hashes the field. -/
def frozenNode : ClassTable :=
  [("N", { name := "N", bases := [], mro := ["N"], fullMro := ["N", "object"], layout := [],
           ownLayout := [], ownMethods := [], isExc := false, isDataclass := true,
           isTypedDict := false, fields := [{ name := "nxt" }], total := true })]

def nodeAt : Loc := ⟨NodeId.root.child 202, .obj "N", true⟩

-- A chain of frozen dataclass instances built by `n = N(n)` may nest deeply as a key, since its
-- hash hashes the fields; an object that hashes by identity doesn't (above).
#guard (AState.empty.heapSet nodeAt (.field "nxt") (V [.tobj "N"] [nodeAt])).mayNestDeeplyAsKey
  frozenNode (V [.tobj "N"] [nodeAt])

/-- `frozenNode`, and a class `M(N)` that inherits the generated `__hash__`
(`HashKind.unknown`). -/
def frozenSubclass : ClassTable :=
  frozenNode ++
  [("M", { name := "M", bases := ["N"], mro := ["M", "N"], fullMro := ["M", "N", "object"],
           layout := [], ownLayout := [], ownMethods := [], isExc := false, isDataclass := false,
           isTypedDict := false, fields := [], total := true })]

def subNodeAt : Loc := ⟨NodeId.root.child 203, .obj "M", true⟩

-- A chain of instances of the subclass, and a value of unknown type, may nest deeply as a key.
#guard (AState.empty.heapSet subNodeAt (.field "nxt") (V [.tobj "M"] [subNodeAt])).mayNestDeeplyAsKey
  frozenSubclass (V [.tobj "M"] [subNodeAt])
#guard AState.empty.mayNestDeeplyAsKey [] anyV

-- An unknown value, a container without a location, and a list whose elements are unknown, as a
-- root parameter annotated `list` has them, may nest deeply.
#guard AState.empty.mayNestDeeply anyV
#guard AState.empty.mayNestDeeply (V [.ttuple])
#guard (AState.empty.heapSet listAt .elem anyV).mayNestDeeply (V [.tlist] [listAt])
#guard !(AState.empty.heapSet listAt .elem (V [.tint])).mayNestDeeply (V [.tlist] [listAt])

def runAll : IO Unit := pure ()

end StrataPython.Admission.PyLateV0.Tests.Cells
