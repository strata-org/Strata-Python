/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Exec.Sem
public import StrataDyn.Exec.Base
public import StrataDyn.Core.Policy
-- For `targetName`'s body: the shape of a heap instruction's name (`heapOpName_shape`).
import all StrataDyn.Core.Policy
public import StrataDyn.Core.Vocab

set_option autoImplicit false

/-!
# The heap of a Core-shaped environment: objects, fields and state variables

A policy declares **object types**, each with fields, and **globals** (`Core.Policy.objects`,
`Core.Policy.globals`): the state the target holds.  `#dyn_core_env` (`StrataDyn/Core/Env.lean`) gives the target, per
object type `T`:

* the type of a reference to a `T`, `core.T`: a datatype with one constructor, `core.refT
  (addr : Int)`, so that the address has the mark of its object type;
* the **heap instructions** (`Policy.HeapOp`): `core.heapNew_T : T`, which allocates an object
  whose fields hold their types' initial values, and per field `f : F`, `core.heapGet_T_f (ref :
  T) : F` and `core.heapSet_T_f (ref : T) (value : F) : Unit`.

A field's value is an ordinary value: what a list or a dict does is the pure operations of
`core.Map` and `base.Sequence` (`StrataDyn/Core/Vocab.lean`) on a field read, then a field
write.

The target also has **state variables** (`Policy.stateVars`), each read by `core.varGet_x` and
written by `core.varSet_x`: the policy's globals; and, when it has object types, what the heap
is once it is threaded, its heap instructions replaced by reads and writes of maps: the
allocation counter `next : Int`
and, per field `f : F` of `T`, the map `T_f : Map T F` from references to the field's values.
And it has the constant map `core.mapConst_K [v] (default : v) : Map K v` of each key type `K`
of a map among the types of the fields and the state variables (`Policy.mapKeys`).

The rules run over these world parts: `Objects T Row`, the objects of the type `T` by address,
each a row of its fields' values; and `Var x V`, the value of the state variable `x`.  An
allocation takes its address from the counter's variable, so the heap instructions and the
state variables of the threaded heap share it; the objects and the field maps are two
representations, and a module uses one.  A field read or write at an address the heap has no
object of the type at faults (`Fault.failure`).

Which heap operation an instruction is (`Policy.heapOp?`) is a search of every object type's
instruction names; compiled code first tests the shape all of them have
(`Policy.heapOp?_eq_heapOpGuarded?`, a `@[csimp]` equation).
-/

namespace Strata.Dyn.Core

public section

namespace Policy

/-- The type of a reference to an object of the type `o`. -/
def Object.refType (p : Policy) (o : Object) : TypeExpr.Raw := .app (p.targetName o.name) #[]

/-- The reference type of `o`, as a datatype the target declares: one constructor holding the
address. -/
def Object.datatype (o : Object) : Datatype where
  name := o.name
  ctors := #[{ name := "ref" ++ o.name
               fields := #[{ name := "addr", type := .app Base.Int.name #[] }] }]

/-- The constructor of a reference to an object of the type `o`, of its address. -/
def Object.refCtor (p : Policy) (o : Object) : Name := p.targetName ("ref" ++ o.name)

/-- A heap instruction on objects of one type. -/
inductive HeapOp where
  /-- A new object, its fields at their types' initial values. -/
  | new
  | get (field : Field)
  | set (field : Field)

/-- The heap instructions of the object type `o`. -/
def Object.ops (o : Object) : Array HeapOp := #[.new] ++ o.fields.flatMap fun f => #[.get f, .set f]

/-- The instruction of `op` on objects of the type `o`: `core.heapGet_T_f`. -/
def heapOpName (p : Policy) (o : Object) : HeapOp → Name
  | .new => p.targetName s!"heapNew_{o.name}"
  | .get f => p.targetName s!"heapGet_{o.name}_{f.name}"
  | .set f => p.targetName s!"heapSet_{o.name}_{f.name}"

/-- The object type and heap operation the instruction `name` is, if it is one. -/
def heapOp? (p : Policy) (name : Name) : Option (Object × HeapOp) :=
  p.objects.findSome? fun o => (o.ops.find? (p.heapOpName o · == name)).map (o, ·)

/-- `heapOp?`, deciding first on the shape every heap instruction's name has
(`heapOpName_shape`): one component under the target namespace, starting with `heap`.  Most
instructions a pass asks about fail that test, and so build no object type's instruction
names. -/
def heapOpGuarded? (p : Policy) (name : Name) : Option (Object × HeapOp) :=
  match name with
  | .str (.str .base ns) s =>
    if ns == p.targetNamespace && s.startsWith "heap" then p.heapOp? name else none
  | _ => none

/-- A heap instruction's name is one component under the target namespace, starting with
`heap`. -/
private theorem heapOpName_shape (p : Policy) (o : Object) (op : HeapOp) :
    ∃ s, p.heapOpName o op = .str (.str .base p.targetNamespace) s ∧ s.startsWith "heap" := by
  cases op <;>
    exact ⟨_, rfl, by simp [String.startsWith_string_iff, String.toList_append, toString]⟩

/-- A name no heap instruction has is no heap operation. -/
private theorem heapOp?_eq_none {p : Policy} {name : Name} (h : ∀ o op, p.heapOpName o op ≠ name) :
    p.heapOp? name = none := by
  simp [heapOp?, Array.findSome?_eq_none_iff, Array.find?_eq_none, h]

/-- Compiled code decides on the name's shape first. -/
@[csimp] theorem heapOp?_eq_heapOpGuarded? : @heapOp? = @heapOpGuarded? := by
  funext p name
  unfold heapOpGuarded?
  split
  · next ns s =>
    split
    · rfl
    · next hg =>
      refine heapOp?_eq_none fun o op he => hg ?_
      obtain ⟨s', hs', hst⟩ := heapOpName_shape p o op
      rw [hs'] at he
      cases he
      simp [hst]
  · next hn =>
    refine heapOp?_eq_none fun o op he => ?_
    obtain ⟨s', hs', -⟩ := heapOpName_shape p o op
    exact hn _ _ (hs' ▸ he).symm

/-- `core.Map k v`. -/
def mapType (k v : TypeExpr.Raw) : TypeExpr.Raw := .app Vocab.Map.name #[k, v]

/-- The state variable of the allocation counter: the next address. -/
def counterVar : Global := { name := "next", type := .app Base.Int.name #[] }

/-- The state variable of the field `f` of the object type `o`: the map from references to the
field's values. -/
def Object.fieldVar (p : Policy) (o : Object) (f : Field) : Global :=
  { name := s!"{o.name}_{f.name}", type := mapType (o.refType p) f.type }

/-- The allocation counter, if the policy has object types, whose references it hands out. -/
def counter? (p : Policy) : Option Global := if p.objects.isEmpty then none else some counterVar

/-- The maps of the fields, one per field of each object type. -/
def fieldVars (p : Policy) : Array Global := p.objects.flatMap fun o => o.fields.map (o.fieldVar p)

/-- The state variables of the threaded heap: the counter and one map per field, when the
policy has object types.  A pass picks state variables by role, the counter (`counter?`), the
fields' maps (`fieldVars`) and the globals, never by name: a policy without objects may have a
global spelt as the counter. -/
def heapVars (p : Policy) : Array Global := p.counter?.toArray ++ p.fieldVars

/-- The state variables of the target: those of the threaded heap, then the globals. -/
def stateVars (p : Policy) : Array Global := p.heapVars ++ p.globals

/-- Whether the state variable `name` is frozen: a frozen global, or the map of a frozen
field, which nothing changes at an object that exists. -/
def isFrozenVar (p : Policy) (name : String) : Bool :=
  p.globals.any (fun g => g.frozen && g.name == name) ||
    p.objects.any fun o => o.fields.any fun f =>
      o.frozen.contains f.name && (o.fieldVar p f).name == name

/-- The instruction that reads the state variable `g`. -/
def varGetName (p : Policy) (g : Global) : Name := p.targetName s!"varGet_{g.name}"

/-- The instruction that writes the state variable `g`. -/
def varSetName (p : Policy) (g : Global) : Name := p.targetName s!"varSet_{g.name}"

/-- The key types of the maps within `t`. -/
def mapKeysIn (t : TypeExpr.Raw) : Array TypeExpr.Raw :=
  (t.fold (β := TypeExpr.Raw × Array TypeExpr.Raw) (fun i => (.var i, #[]))
    (fun h args =>
      (.app h (args.map (·.1)),
        (if h == Vocab.Map.name then (args[0]?.map (·.1)).toArray else #[]) ++ args.flatMap (·.2)))
    (fun elems => (.list (elems.map (·.1)), elems.flatMap (·.2)))).2

/-- The key types of the maps among the types of the fields and the state variables, each
once. -/
def mapKeys (p : Policy) : Array TypeExpr.Raw :=
  let types := p.objects.flatMap (·.fields.map (·.type)) ++ p.stateVars.map (·.type)
  (types.flatMap mapKeysIn).foldl (init := #[]) fun keys k =>
    if keys.any (·.beq k) then keys else keys.push k

/-- The constant map of the key type `key`, a type without arguments: `core.mapConst_K`. -/
def mapConstName? (p : Policy) : TypeExpr.Raw → Option Name
  | .app h #[] => some (p.targetName s!"mapConst_{lastComponent h}")
  | _ => none

/-- Whether the instruction `name` is the constant map of a key type of the policy.  The last
component of every `mapConstName?` starts with `mapConst_`, so testing that first spares the
other names the keys, a fold over every type of the policy. -/
def isMapConst (p : Policy) (name : Name) : Bool :=
  (lastComponent name).startsWith "mapConst_" && p.mapKeys.any (p.mapConstName? · == some name)

/-- Whether the target has a world: the policy declares state variables. -/
def holdsState (p : Policy) : Bool := !p.stateVars.isEmpty

end Policy

end

namespace State

open Strata.Dyn.Exec

@[expose] public section

/-- The value of the state variable `name`. -/
structure Var (name : String) (V : Type) where
  value : V

/-- The objects of the type `name`, by address: each the row of its fields' values. -/
structure Objects (name : String) (Row : Type) where
  rows : Array (Int × Row) := #[]
deriving Inhabited

variable {ε : Eff} {E : Type}

/-- The row at `a` of `rows`, if there is one. -/
def rowAt? {R : Type} (rows : Array (Int × R)) (a : Int) : Option R :=
  (rows.find? (·.1 == a)).map (·.2)

/-- `rows` with the row at `a` replaced by `f` of it. -/
def modifyRow {R : Type} (rows : Array (Int × R)) (a : Int) (f : R → R) : Array (Int × R) :=
  rows.map fun (b, r) => if b == a then (b, f r) else (b, r)

namespace Var

variable (name : String) (V : Type) [HasPart ε.W (Var name V)]

def get : Sem ε E V := do
  return (← getThe (Var name V)).value

def set (v : V) : Sem ε E Unit :=
  modifyThe (Var name V) fun _ => ⟨v⟩

end Var

namespace Objects

variable (name : String) (Row : Type) [HasPart ε.W (Objects name Row)]

/-- A new object with the fields `initial`, at the next address of the counter's variable,
which is named `counter`; the reference `ref` makes of the address. -/
def new (counter : String) [HasPart ε.W (Var counter Int)] {R : Type} (ref : Int → R)
    (initial : Row) : Sem ε E R := do
  let a ← modifyGetThe (Var counter Int) fun c => (c.value, ⟨c.value + 1⟩)
  modifyThe (Objects name Row) fun s => { rows := s.rows.push (a, initial) }
  return ref a

/-- The field `field` projects of the object at `a`, or a fault naming `op`. -/
def get {F : Type} (op : String) (field : Row → F) (a : Int) : Sem ε E F := do
  match rowAt? (← getThe (Objects name Row)).rows a with
  | some row => return field row
  | none => semanticFailure s!"{op}: no {name} at address {a}"

/-- The object at `a` replaced by `update` of it, or a fault naming `op`. -/
def set (op : String) (update : Row → Row) (a : Int) : Sem ε E Unit := do
  discard <| get name Row op id a
  modifyThe (Objects name Row) fun s => { rows := modifyRow s.rows a update }

end Objects

end

end State

end Strata.Dyn.Core
