/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Exec.World
public import StrataDyn.Exec.Effects
public import StrataPython.Dyn.Sem.Store
public import StrataPython.Dyn.Sem.Hash
public import Std.Data.TreeMap

set_option autoImplicit false

/-!
# Python's world

The world at the run token `σ` has six parts, each of its own type, so that a rule names the parts
it uses:

* `ObjStore σ`, the objects;
* `Modules σ`, each module's object and its global cells by name, and the run's model table;
* `Handled`, the exception being handled;
* `Depth`, the number of the program's Python frames and CPython's C recursion count;
* `ReprGuard`, the objects whose `repr` is being computed;
* `Output`, what the program wrote to standard output.

`Depth` and `ReprGuard` are bookkeeping: a rule may change them while it runs, and leaves them as
it found them.  The primitives that change `Depth` (a call, the call bracket, and the two depth
counts) write back what they changed before they go on: a call and the bracket the whole depth,
a depth count its own counter (`Prim.callClosureT_restores`,
`Prim.callClosureT_restores_withDefaults`, `Prim.bracketed_restores`, `Prim.withDepth_restores`,
`Prim.withPyDepth_restores`).

The effects of a rule (`Effects.Within`) are stated relative to its operation's `Start`, through
`spec`: `same` allows new objects, new entries of the module table and changes of the
bookkeeping parts, and `immEq` says which worlds a `pure` operation can't tell apart.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn.Exec

@[expose] public section

/-- A module's object id, and its global cells by name.  A cell made on first use holds
`undef`. -/
structure ModuleEntry (σ : Type) [Store σ] where
  obj : ObjId
  cells : Std.TreeMap String (Ref σ Value) := {}

/-- A class of the run's model modules, as the run's start made it: its module, its name, its
object, and the methods that the program reads from its instances, each with the function object
of its adapter: the methods the class declares, since its base is `object` and it inherits none. -/
structure ModelClassRow where
  «module» : String
  name : String
  cls : ObjId
  methods : Array (String × ObjId) := #[]

/-- **A run's model table**, which the run's start makes: the model modules, by name, each
attribute of each, with its module, its name and its value (`Value.model`), in the order of the
run's set, and the modules' classes, in that order. -/
structure ModelTable where
  modules : Array String := #[]
  attrs : Array (String × String × Value) := #[]
  classes : Array ModelClassRow := #[]

/-- The attributes of the model module `module` and their values, if it is one. -/
def ModelTable.attrsOf (t : ModelTable) (module : String) : Option (Array (String × Value)) :=
  if t.modules.contains module then
    some (t.attrs.filterMap fun (m, n, v) => if m == module then some (n, v) else none)
  else none

/-- **The run's class `name` of the model module `module`**, if the run's set declares it: its
row. -/
def ModelTable.classRow? (t : ModelTable) (module name : String) : Option ModelClassRow :=
  t.classes.find? fun r => r.module == module && r.name == name

/-- An object that a run's model table registers: a class of the run, or an instance whose exact
class is one, each with the class's row. -/
inductive ModelObj where
  | cls (row : ModelClassRow)
  | inst (row : ModelClassRow)

/-- **What the table registers the object `id`, of the class `c`, as**: a class of the run, or an
instance whose exact class is one; `none` for every other object, and for every object of a run
with no classes. -/
def ModelTable.objKind? (t : ModelTable) (id : ObjId) (c : Value) : Option ModelObj :=
  if t.classes.isEmpty then none
  else match t.classes.find? (·.cls == id) with
    | some r => some (.cls r)
    | none => match c with
      | .obj cid => (t.classes.find? (·.cls == cid)).map .inst
      | _ => none

/-- What the table registers the object `id` of the store `st` as (`objKind?` at its class). -/
def ModelTable.objIn? {σ : Type} [Store σ] (t : ModelTable) (st : ObjStore σ) (id : ObjId) :
    Option ModelObj :=
  (st.get? id).bind (t.objKind? id ·.cls)

/-- What `k` is, in words. -/
def ModelObj.what : ModelObj → String
  | .cls r => s!"the model's class {r.module}.{r.name}"
  | .inst r => s!"an instance of the model's class {r.module}.{r.name}"

/-- The gap of every look at an object that the table registers which the semantics doesn't
model: every look at a class of the run, and every look at an instance but a read of a method that
its class declares, as the SDK's objects answer the rest in ways the semantics doesn't know. -/
def ModelObj.gap (k : ModelObj) : String :=
  match k with
  | .cls _ => s!"a look at {k.what} is not modelled"
  | .inst _ => s!"a look at {k.what}, other than a read of a method it declares, is not modelled"

/-- The modules, by name, and the run's model table, which a run's start gives and no rule
changes. -/
structure Modules (σ : Type) [Store σ] where
  map : Std.TreeMap String (ModuleEntry σ) := {}
  models : ModelTable := {}

/-- The exception being handled, `None` if none. -/
structure Handled where
  exc : Value := .none
  deriving Repr, Inhabited

/-- The number of the program's Python frames (`py`), the module's own frame included; CPython's C
recursion count (`c`); and how many call brackets of built-ins that run user code are open
(`bracket`).  Only a bracket's own edges (`bracketed`, `callClosureT`) change `bracket`:
at `calls`, an update whose world is inside a bracket may change what `Same` guards, though never
what `Frozen` keeps (`WorldSpec.inCall`). -/
structure Depth where
  py : Nat := 1
  c : Nat := 0
  bracket : Nat := 0
  deriving Repr, Inhabited, DecidableEq

/-- The number of values that `v` holds through tuples, itself included: the same for equal values,
and smaller for a value inside a tuple than for the tuple. -/
def Value.nodes : Value → Nat
  | .tuple xs => xs.attach.foldl (fun n ⟨x, _⟩ => n + x.nodes) 1
  | _ => 1
termination_by v => sizeOf v
decreasing_by have := Array.sizeOf_lt_of_mem ‹_›; simp_all; omega

/-- A key of the `repr` guard: an object by its id, or a tuple by its items and their `nodes`,
since the semantics can't tell a tuple apart from an equal one. -/
inductive ReprKey where
  | obj (id : ObjId)
  | tuple (items : Array Value) (nodes : Nat)
  deriving Repr, Inhabited

/-- The values whose `repr` is being computed, as CPython's `Py_ReprEnter` list. -/
structure ReprGuard where
  active : Array ReprKey := #[]
  deriving Repr, Inhabited

/-- What the program wrote to standard output, in pieces. -/
structure Output where
  pieces : Array String := #[]
  deriving Repr, Inhabited, DecidableEq

/-- Python's world at the run token `σ`. -/
structure World (σ : Type) [Store σ] where
  store : ObjStore σ := {}
  modules : Modules σ := {}
  handled : Handled := {}
  depth : Depth := {}
  guard : ReprGuard := {}
  out : Output := {}

#dyn_world World

variable {σ : Type} [Store σ]

/-- What a rule's computation reads once, at the start of its activation: objects with smaller ids
existed before the activation. -/
structure Start where
  storeSize : Nat
  deriving Repr, Inhabited, DecidableEq

/-- What a `pure` operation may read of an old object: its class, and a function's code, with its
defaults.  The rest of an old object may change, a function's name and module included. -/
def Obj.imm (o : Obj σ) : Value × Option (FuncCode σ) :=
  (o.cls, match o.payload with | .func f => some f.code | _ => none)

/-- Every entry of the module table of `w` is in that of `w'`, unchanged. -/
def Modules.Extends (m m' : Modules σ) : Prop :=
  ∀ (k : String) (e : ModuleEntry σ), m.map[k]? = some e →
    ∃ e', m'.map[k]? = some e' ∧ e'.obj = e.obj ∧
      ∀ (n : String) (r : Ref σ Value), e.cells[n]? = some r → e'.cells[n]? = some r

/-- The module table with the cell `r` of `name` in `module`, whose object is `obj` if the table
has no entry for `module` yet. -/
def Modules.withCell (m : Modules σ) (module name : String) (obj : ObjId) (r : Ref σ Value) :
    Modules σ :=
  match m.map[module]? with
  | some e => { m with map := m.map.insert module { e with cells := e.cells.insertIfNew name r } }
  | none => { m with map := m.map.insert module ⟨obj, (∅ : Std.TreeMap String (Ref σ Value)).insert name r⟩ }

/-- The module table with a new entry for `name`, whose object is `obj` and which has no cells,
if the table has none for `name`; the table as it is otherwise. -/
def Modules.addNew (m : Modules σ) (name : String) (obj : ObjId) : Modules σ :=
  if (m.map[name]?).isSome then m else { m with map := m.map.insert name ⟨obj, {}⟩ }

/-- The global cell `name` of `module`, if the module table holds it. -/
def Modules.cell? (m : Modules σ) (module name : String) : Option (Ref σ Value) :=
  (m.map[module]?).bind fun e => e.cells[name]?

/-- The world `w'` changes none of the state of `w` that an operation must leave alone: the
objects that existed before the start `s`, the entries of the module table, the exception being
handled, and the output.  New objects, new entries and the bookkeeping parts may
change. -/
def Same (s : Start) (w w' : World σ) : Prop :=
  w.store.size ≤ w'.store.size ∧
  (∀ id o, id < s.storeSize → w.store.get? id = some o → w'.store.get? id = some o) ∧
  w.modules.Extends w'.modules ∧ w'.handled.exc = w.handled.exc ∧ w'.out = w.out

/-- Two worlds that a `pure` operation with the start `s` can't tell apart: the same objects since
`s`, the same class and code for each older object, and the same module table: the same object
and the same cells for each module. -/
def ImmEq (s : Start) (w₁ w₂ : World σ) : Prop :=
  w₁.store.size = w₂.store.size ∧
  (∀ id, s.storeSize ≤ id → w₁.store.get? id = w₂.store.get? id) ∧
  (∀ id, id < s.storeSize → (w₁.store.get? id).map Obj.imm = (w₂.store.get? id).map Obj.imm) ∧
  (∀ k : String, (w₁.modules.map[k]?).map (ModuleEntry.obj (σ := σ)) =
    (w₂.modules.map[k]?).map (ModuleEntry.obj (σ := σ))) ∧
  ∀ (k n : String), w₁.modules.cell? k n = w₂.modules.cell? k n

/-- `o'` has the class of `o`; if `o` is a tuple, its items; and if `o` is a function, its code,
with the `__defaults__` tuple and the `__kwdefaults__` dict that its calls pass, and its captures'
objects (`FuncObj.freeCells`), as CPython's read-only `__closure__`.  The entries of that dict, and
the objects that the tuple names, are not part of it: they may change. -/
def Obj.Frozen (o o' : Obj σ) : Prop :=
  o'.cls = o.cls ∧ (∀ xs, o.payload = .tuple xs → o'.payload = .tuple xs) ∧
    ∀ fo, o.payload = .func fo →
      ∃ fo', o'.payload = .func fo' ∧ (fo'.code, fo'.freeCells) = (fo.code, fo.freeCells)

/-- **`w'` keeps every object of `w`, with its class, a tuple's items and a function's code and
captures**: what no update of a rule changes, at any level (`spec`'s `step`).  The rest of an
object may change, and new objects may be made. -/
def Frozen (w w' : World σ) : Prop :=
  ∀ id o, w.store.get? id = some o → ∃ o', w'.store.get? id = some o' ∧ Obj.Frozen o o'

/-- A world whose store grows by one object. -/
def World.allocObj (o : Obj σ) (w : World σ) : World σ := { w with store := (w.store.alloc o).1 }

/-- A world whose object `id` is changed by `f`. -/
def World.updObj (id : ObjId) (f : Obj σ → Obj σ) (w : World σ) : World σ :=
  { w with store := w.store.update id f }

/-- A world is inside a call bracket when one is open.  A call into Python lowers the marker for
the callee's run (`callClosureT`), so the marker is set only while the built-in body that opened
the bracket runs, not in the rules of the Python code that it calls. -/
instance : HasInCall (World σ) := ⟨fun w => w.depth.bracket != 0⟩

/-- The value that the name `name` of `dir(builtins)` is bound to. -/
def builtinValue (name : String) : Value :=
  match name with
  | "None" => .none
  | "True" | "__debug__" => .bool true
  | "False" => .bool false
  | "Ellipsis" => .ellipsis
  | "NotImplemented" => .notImplemented
  | _ => match Builtin.ofName? name with
    | some b => .builtin b
    | none => match Builtin.strNames.lookup name with
      | some v => .ofString v
      | none => .undef name

/-- The `builtins` module's dict: every name of `vars(builtins)`, in its order. -/
def builtinsDict : DictTable :=
  Builtin.dictNames.foldl (fun t n =>
    t.insertNew ⟨strHash (.ofString n), .ofString n, .builtin⟩ (builtinValue n)) .empty

/-- The initial world: the `builtins` module, object `1`, whose `__dict__`, object `0`, binds
every name of `vars(builtins)` to its value. -/
def w0 : World σ where
  store := ⟨#[⟨.builtin .dict, none, #[], .dict builtinsDict⟩,
    ⟨.builtin .module, some 0, #[], .module ⟨"builtins", #[], false, .builtins⟩⟩]⟩
  modules := { map := Std.TreeMap.empty.insert "builtins" ⟨1, {}⟩ }

/-- A table starts its runs from the initial world. -/
instance : Inhabited (World σ) := ⟨w0⟩

end

end StrataPython.Dyn.Sem
