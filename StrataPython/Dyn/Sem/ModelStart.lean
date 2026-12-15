/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Table
public import StrataDyn.Exec.Run
public import StrataPython.Dyn.ModelModules
public import StrataPython.Dyn.Sem.Modules.ModelClasses

set_option autoImplicit false

/-!
# The start of a run with model modules

A run whose program imports model modules (`RunModels`, `StrataPython/Dyn/ModelModules.lean`)
starts from a world that holds the classes of the model modules, each attribute's value
(`Value.model`), whose adapter is a function object of the adapters' module
(`ModelModules.adapters`), a function object for each method that a class declares, and the run's
model table, from which the modules' import hooks take the values (`Modules.importModel`) and the
typed class tests the classes (`classDenoted`). `modelStart` makes that world, before any step,
from the set and the run's module. Each adapter's function object is the one that
`py.mkClosure[[]]` makes for the module's function of the adapter's name, which takes Python's
calling convention. It refuses a set that `RunModels.check` refuses, an adapter that is no such
function, and an adapter name with a second function, so that a call of an attribute calls exactly
its named adapter; after the adapters' module's body, the run's start also refuses a name that the
module binds to anything else (`unboundAdapter?`, `Run.lean`). The walk of the rules' writers
(`TableCert.lean`) shows that no rule writes the model table, so the table that the hooks read in
every state of the run is the start's.

The classes are made first, in the set's order, each by the models' one maker
(`ModelClassRef.make`), which keeps it under a key of the module table that no import can spell
(`Modules.modelClassModule`): no module binds it. The start runs the maker's computation itself
(`runAtStart`). Its refusals of a maker that stops, raises, chooses or asks the machine for
anything, and of a class that is no object or not the one kept under its key, are defensive: a set
that `RunModels.check` accepts reaches none, as each class's maker is `modelClassWith` with the
metaclass `type` and the base `object`, under a key no other class of the set has. So is the gap
of a method read on an instance whose `__dict__` has keys that may run code (`Prim.modelMethod?`):
every write to such an instance stops with a gap, and nothing of a run makes one yet. Each class's
row of the model table holds the object that the maker returned, the one it keeps under the
class's key, and the class's methods, each with the function object of its adapter.

`startBinds` checks, for a world, that each attribute's entry of the table is the value of a
function object whose code is its named adapter's, with no cells and no defaults; `modelStart_binds`
(`ModelStartProps.lean`) proves that it holds of every world that `modelStart` makes, and
`modelStartBy_classes` that each class's row holds the class that the module table keeps under
its key.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn

@[expose] public section

/-- The tags of the parameters of Python's calling convention: the args tuple and the kwargs
dict. -/
def pyCallParams : List Ty := [PySem.T.py.Value, PySem.T.py.Value]

/-- The tag of the result of Python's calling convention: a value, or the exception raised. -/
def pyCallRet : Ty := PySem.T.base.Except PySem.T.py.Value PySem.T.py.Value

/-- **A model module of `rm` that would shadow a module of the program `lm`**, with that module: one
that is a module of a function of `lm` outside the adapters' module, or a package above one
(`ModelModules.collides`). -/
def programModule? (lm : LModule PySem.model.at) (rm : RunModels) : Option (String × String) :=
  rm.modules.findSome? fun (k, _) => lm.funcs.findSome? fun b => do
    let p ← ModelModules.moduleOf b.name
    if p != ModelModules.adapters && ModelModules.collides k p then some (k, p) else none

/-- The function `code` of `lm`, with its index: the first of that name. -/
def findFunc {M : RunModel} (lm : LModule M) (code : Name) : Option (LBody M × Nat) :=
  lm.funcs.zipIdx.find? (·.1.name == code)

/-- **The index of the adapter `f` in a module `lm` of the run model `M`**, whose tags of Python's
calling convention are `params` and `ret`: the first function `f` of the adapters' module in `lm`,
if it takes that convention, as a function that `py.mkClosure[[]]` binds does, and the module has
no function `f.1`; or why it is not. An adapter that also takes the defaults before the argument
packs is refused. The translator names a second `def` of the name `f.1`
(`Translate.candidate`), which the module then binds instead; the linker refuses two functions of
one name (`adapterIndexAt_only`). -/
def adapterIndexAt {M : RunModel} (params : List Ty) (ret : Ty) (lm : LModule M) (f : String) :
    Except String Nat :=
  match findFunc lm (ModelModules.adapterCode f) with
  | none => .error s!"the adapter {f} is no function of the adapters' module"
  | some (b, i) =>
    if (findFunc lm (.num (ModelModules.adapterCode f) 1)).isSome then
      .error s!"the adapter {f} names more than one function of the adapters' module"
    else if b.params == params && b.ret == ret then .ok i
    -- The defaults tuple and keyword-defaults dict precede the argument packs; both pairs are values.
    else if b.params == params ++ params && b.ret == ret then
      .error s!"the adapter {f} has a default, which an adapter can't have yet"
    else .error s!"the adapter {f} does not take Python's calling convention"

/-- **The index of the adapter `f`** in the module `lm` that the Python semantics runs
(`adapterIndexAt`, `adapterIndex_eq_at`). -/
def adapterIndex (lm : LModule PySem.model.at) (f : String) : Except String Nat :=
  adapterIndexAt pyCallParams pyCallRet lm f

/-- The function object of the adapter `f`, function `i` of the run's module: the one that
`py.mkClosure[[]]` makes for the function `f` of the adapters' module, with no cells
(`Rules.funcObj`). -/
def adapterObj (i : Nat) (f : String) : Obj Run :=
  let code : FnRef Run [Value, Value] (Except Value Value) := ⟨⟨i, 0, trivial⟩⟩
  ⟨.builtin .function, none, #[],
    .func { code := .plain code, name := f, «module» := Value.ofString ModelModules.adapters,
            freeCells := some #[], classBody := f == "<body>" }⟩

/-- **The index of each adapter's function** in the run's module, or why it has none: in the module
that the Python semantics runs, `adapterIndex`; in a raw linked module, its function positions. -/
abbrev AdapterIndex := String → Except String Nat

/-- The attribute `ma.2` of the model module `ma.1`, with the index of its adapter. -/
def resolveAttr (index : AdapterIndex) (ma : String × ModelAttr) :
    Except String (String × ModelAttr × Nat) :=
  return (ma.1, ma.2, ← index ma.2.adapter)

/-- The method `mm.2.2` of the class `mm.2.1` of the model module `mm.1`, with the index of its
adapter. -/
def resolveMethod (index : AdapterIndex) (mm : String × String × ModelAttr) :
    Except String (String × String × ModelAttr × Nat) :=
  return (mm.1, mm.2.1, mm.2.2, ← index mm.2.2.adapter)

/-! ## The classes -/

/-- The spec of the class `c` of the model module `module`: a class whose instances have a
`__dict__`, with `__module__`. Its methods, which the run's model table gives, and `__getattr__`,
for the SDK client's own, stop with a gap at a lookup on the class. A read on an instance of a
method the class declares gives the instance's own `__dict__` entry of that name, if it has one,
and otherwise the method bound to the instance (`Prim.modelMethod?`), before any look at the class
(`Proto.getAttrRaw`); a read of any other attribute stops with a gap when it asks for the
instance's class (`Prim.gatedClass`), before any `__getattr__` lookup, and so does any write to the
class or to an instance's attribute. -/
def runClassSpec (module : String) (c : RunModelClass) : Modules.ClassSpec where
  name := c.name
  qualname := c.name
  «module» := module
  instanceDict := true
  writesGap := true
  instanceWritesGap := true
  entries := #[.str "__module__" module]
  gapped := #["__getattr__"] ++ c.methods.map (·.name)

/-- **The reference of the class `c` of the model module `module`**: of the metaclass `type`,
with the base `object` and its spec (`runClassSpec`). -/
def runClassRef (module : String) (c : RunModelClass) : Modules.ModelClassRef :=
  .model (runClassSpec module c) (.builtin .type) [.builtin .object]

/-- The modules of the library's classes (`ModelClassDecl.all`) and the fixed modules. The module
table keeps a library's class under a key of its module and qualified name
(`Modules.modelClassModule`), and a qualified name may have dots, so a class of the run whose
module is one of these or below one could take its key. -/
def libraryClassModules : List String :=
  ModelModules.fixed ++ (Modules.ModelClassDecl.all.toList.map (·.spec.module)).eraseDups

/-- Why the classes of the model module `m` can't be the run's: `m` is a module of the library's
classes, or below one, by its dotted parts (`types.A`, not `typesA`). -/
def libraryClash? (m : String) : Option String :=
  (libraryClassModules.find? fun l => m == l || m.startsWith (l ++ ".")).map fun l =>
    s!"the classes of {m} could take the keys of the library's classes of {l}"

/-- Why the classes of `rm` can't be the run's: the first module whose classes could take the keys
of the library's (`libraryClash?`). A module whose group of classes is empty has no class key. -/
def classClash? (rm : RunModels) : Option String :=
  rm.classes.toList.findSome? fun (m, cs) => if cs.isEmpty then none else libraryClash? m

/-- The first module of `lm`'s functions whose name starts with `<`, other than the adapters'
module: the run keeps every module name with that prefix for itself, as the module table's keys of
the models' classes have it (`Modules.modelClassModule`). -/
def reservedModule? (lm : LModule PySem.model.at) : Option String :=
  lm.funcs.toList.findSome? fun b => (ModelModules.moduleOf b.name).filter fun m =>
    m.startsWith "<" && m != ModelModules.adapters

/-- Why the start can't take a tree that stopped with `s`. -/
def stopText {E : Type} : Stop E → String
  | .fault (.gap msg) => msg
  | .fault f => s!"a fault {repr f}"
  | .jump _ => "an exit"

mutual
/-- **The start's reading of a tree** that only reads and updates the world, from the world `w`:
its result and the world it leaves; or why the start can't take it: it stops, chooses, or asks the
machine for a cell, a closure or a call. -/
def startRead {ε : Eff} {E R : Type} : Sem ε E R → ε.W → Except String (R × ε.W)
  | .ret a, w => .ok (a, w)
  | .stop s, _ => .error (stopText s)
  | .choose _, _ => .error "a choice"
  | .vis _ _, _ => .error "a request to the machine"
  | .update f, w => startRead.after (f w)

/-- An update's new world and continuation, the continuation read from the new world. -/
def startRead.after {ε : Eff} {E R : Type} : ε.W × Sem ε E R → Except String (R × ε.W)
  | (w, k) => startRead k w
end

/-- **A computation of the rules, run at the start** from the world `w`, with the machine's tags:
its result or the exception it raises, and the world it leaves; or why the start can't take it
(`startRead`). -/
def runAtStart {e : Effects.Level} {fr : Bool} {α : Type} (x : @PyM Run _ ⟨PySem.interp Run⟩ e fr α)
    (w : World Run) : Except String (Except Value α × World Run) :=
  letI : Decode Run := ⟨PySem.interp Run⟩
  startRead (treeOf x.1 [] [] Empty (pyTags Run) #[] ⟨0⟩ (fun a => .ret (.ok a))
    fun v => .ret (.error v)) w

/-- **The class that the module table of `w` keeps** under the key of the class `name` of the
model module `module` (`Modules.modelClassModule`), as the models' maker keeps it: the object that
the made module of that key holds as its value `class`. -/
def keptClass? (w : World Run) (module name : String) : Option ObjId := do
  let e ← w.modules.map[Modules.modelClassModule module name]?
  match w.store.get? e.obj with
  | some { payload := .module { kind := .made attrs, .. }, .. } =>
    match attrs.find? (·.1 == "class") with
    | some (_, .obj id) => some id
    | _ => none
  | _ => none

/-- The object of a class that the maker returned, or why it is none. -/
def classObj : Value → Except String ObjId
  | .obj id => .ok id
  | _ => .error "a model module's class is no object"

/-- **The classes `cs` of the run, made from the initial world**: the maker's computation over the
classes' references in order (`ModelClassRef.makeAll`), each made once and kept by the module
table, and the world it leaves, with each class's object, the one that the table keeps under its
key (`keptClass?`); or why the start can't make them. -/
def startClasses (cs : List (String × RunModelClass)) : Except String (World Run × Array ObjId) :=
  letI : Decode Run := ⟨PySem.interp Run⟩
  match runAtStart (Modules.ModelClassRef.makeAll (m := PyM Run .writes true)
      (cs.map fun (m, c) => runClassRef m c)) w0 with
  | .error why => .error s!"the start can't make the model modules' classes: {why}"
  | .ok (.error _, _) => .error "the making of the model modules' classes raised"
  | .ok (.ok made, w) => do
    let ids ← made.mapM classObj
    unless (cs.zip ids).all fun x => keptClass? w x.1.1 x.1.2.name == some x.2 do
      throw "a model module's class is not the one the module table keeps under its key"
    return (w, ids.toArray)

/-! ## The start's world -/

/-- **The rows of the classes `cs`**, in order, made as the objects `ids`: each with its module,
name and object, and its methods, each with the function object of its adapter, the function
objects of the declared methods (`ModelClasses.methods`) being the ids from `methodBase` on, each
class's after those of the classes before it. -/
def classRows (cs : ModelClasses) (ids : Array ObjId) (methodBase : Nat) : Array ModelClassRow :=
  (((ModelClasses.flat cs).zip ids.toList).zip
      (((ModelClasses.flat cs).map (·.2.methods.size)).scanl (· + ·) methodBase)).toArray.map
    fun (((m, c), id), j) =>
      { «module» := m, name := c.name, cls := id,
        methods := c.methods.zipIdx.map fun (a, k) => (a.name, j + k) }

/-- The world that the start makes from the model modules `rm`, whose attributes in order, each
with its module and its adapter's index, are `fs`, and whose declared methods are `ms`, with the
classes made in the world `wc` as the objects `ids`: `wc`, with each attribute's adapter's function
object, then each method's, in that order, and the model table of the attributes' values and of
the classes' rows. -/
def startWorld (rm : RunModels) (fs : List (String × ModelAttr × Nat))
    (ms : List (String × String × ModelAttr × Nat)) (wc : World Run) (ids : Array ObjId) :
    World Run :=
  let base := wc.store.size
  { wc with
    store := ⟨wc.store.objs ++ ((fs.map fun x => adapterObj x.2.2 x.2.1.adapter) ++
      ms.map fun x => adapterObj x.2.2.2 x.2.2.1.adapter).toArray⟩
    modules := { wc.modules with
      models := {
        modules := rm.modules.map (·.1)
        attrs := (fs.zipIdx.map fun ((m, a, _), k) => (m, a.name, Value.model m a.name (base + k))).toArray
        classes := classRows rm.classes ids (base + fs.length) } } }

/-- **The world a run with the model modules `rm` starts from**, whose adapters' functions are at
the indices `index` gives: the world in which the start made the classes of `rm`
(`startClasses`), with the function object of each attribute's adapter, in the order of `rm`'s
attributes (`ModelModules.flat`), then of each declared method's (`ModelClasses.methods`), and the
model table of their values and of the classes; or why the run can't start: `rm` fails its check,
a class's module is or is below a module of the library's classes (`libraryClash?`), an adapter
has no index, or the classes' making stops. The start takes the index as a function, so that a
module of any form starts from it: the module that the Python semantics runs (`modelStart`), or a
raw linked module, by its function positions, as the contract semantics can use it. -/
def modelStartBy (index : AdapterIndex) (rm : RunModels) : Except String (World Run) := do
  rm.check
  if let some why := classClash? rm then throw why
  let fs ← (ModelModules.flat rm.modules).mapM (resolveAttr index)
  let ms ← (ModelClasses.methods rm.classes).mapM (resolveMethod index)
  let made ← startClasses (ModelClasses.flat rm.classes)
  return startWorld rm fs ms made.1 made.2

/-- **The world a run of `lm` with the model modules `rm` starts from** (`modelStartBy`), each
adapter the first function of its name in the adapters' module, with Python's calling convention
(`adapterIndex`). -/
def modelStart (lm : LModule PySem.model.at) (rm : RunModels) : Except String (World Run) :=
  modelStartBy (adapterIndex lm) rm

/-- Whether the object `o` is a plain function object whose code is the adapter `f`'s at
`index`, with no cells. A function object with defaults is not such an adapter. -/
def isAdapterObj (index : AdapterIndex) (f : String) (o : Obj Run) : Bool :=
  match index f, o.payload with
  | .ok i, .func { code := .plain c, .. } =>
    o.cls == .builtin .function && c.idx == i && c.captured == 0
  | _, _ => false

/-- **Whether the world `w` binds the model modules `rm` to their adapters at `index`**: its model
table lists `rm`'s modules, and, for each attribute of `rm` in order, its entry is the attribute of
that module and name whose adapter is an object of `w`'s store that is a function object whose
code is the attribute's named adapter's (`isAdapterObj`). -/
def startBinds (index : AdapterIndex) (rm : RunModels) (w : World Run) : Bool :=
  let t := w.modules.models
  let flat := ModelModules.flat rm.modules
  t.modules == rm.modules.map (·.1) && t.attrs.size == flat.length &&
    flat.zipIdx.all fun ((m, a), k) => match t.attrs[k]? with
      | some (m', n, .model m'' n' id) =>
        m' == m && n == a.name && m'' == m && n' == a.name &&
          (match w.store.get? id with
            | some o => isAdapterObj index a.adapter o
            | none => false)
      | _ => false

/-- Whether the object `id` of `w`'s store is a plain function object whose code is the adapter
`f`'s at `index`, with no cells (`isAdapterObj`). -/
def adapterAt (index : AdapterIndex) (w : World Run) (f : String) (id : ObjId) : Bool :=
  (w.store.get? id).any (isAdapterObj index f)

/-- Whether the object `id` of `w`'s store is the class `name` of the module `module`, of the
metaclass `type`, with the one base `base`, and the one that the module table keeps under the
class's key (`Modules.modelClassModule`). -/
def classAt (w : World Run) (module name : String) (base : Value) (id : ObjId) : Bool :=
  let isClass := match w.store.get? id with
    | some { cls := .builtin .type, payload := .cls cd, .. } =>
      cd.name == name && cd.qualname == name && cd.module == module && cd.bases.size == 1 &&
        cd.bases[0]? == some base
    | _ => false
  let kept := match w.modules.map[Modules.modelClassModule module name]? with
    | some e => match w.store.get? e.obj with
      | some { payload := .module { kind := .made attrs, .. }, .. } =>
        attrs.find? (·.1 == "class") == some ("class", .obj id)
      | _ => false
    | none => false
  isClass && kept

/-- **Whether the world `w` holds the classes of the model modules `rm` as their rows say**: its
model table has one row for each class of `rm`, in order, of its module and name, whose object is
that class, with the base `object`, which the module table keeps under the class's key
(`classAt`); and whose methods are the class's, each with a plain function object whose code is
its named adapter's at `index`, with no cells (`adapterAt`). -/
def startClassBinds (index : AdapterIndex) (rm : RunModels) (w : World Run) : Bool :=
  let rows := w.modules.models.classes
  let flat := ModelClasses.flat rm.classes
  rows.size == flat.length && flat.zipIdx.all fun ((m, c), k) => match rows[k]? with
    | none => false
    | some r =>
      r.module == m && r.name == c.name && classAt w m c.name (.builtin .object) r.cls &&
        r.methods.size == c.methods.size &&
        c.methods.zipIdx.all fun (a, i) =>
          r.methods[i]?.any fun (n, id) => n == a.name && adapterAt index w a.adapter id

end

end StrataPython.Dyn.Sem
