/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Table
public import StrataDyn.Exec.Run
public import StrataPython.Dyn.ModelModules

set_option autoImplicit false

/-!
# The start of a run with model modules

A run whose program imports model modules (`RunModels`, `StrataPython/Dyn/ModelModules.lean`)
starts from a world that holds each attribute's value (`Value.model`), whose adapter is a function
object of the adapters' module (`ModelModules.adapters`), and the run's model table, from which the
modules' import hooks take the values (`Modules.importModel`). `modelStart` makes that world, before
any step, from the set and the run's module: each adapter's function object is the one that
`py.mkClosure[[]]` makes for the module's function of the adapter's name, which takes Python's
calling convention. It refuses a set that `RunModels.check` refuses, an adapter that is no such
function, and an adapter name with a second function, so that a call of an attribute calls exactly
its named adapter; after the adapters' module's body, the run's start also refuses a name that the
module binds to anything else (`unboundAdapter?`, `Run.lean`). The walk of the rules' writers
(`TableCert.lean`) shows that no rule writes the model table, so the table that the hooks read in
every state of the run is the start's.

`startBinds` checks, for a world, that each attribute's entry of the table is the value of a
function object whose code is its named adapter's, with no cells and no defaults; `modelStart_binds`
(`ModelStartProps.lean`) proves that it holds of every world that `modelStart` makes.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn

@[expose] public section

/-- The tags of the parameters of Python's calling convention: the args tuple and the kwargs
dict. -/
def pyCallParams : List Ty := [PySem.T.py.Value, PySem.T.py.Value]

/-- The tags of the parameters of the code of a `def` with a default: its `__defaults__` tuple and
its `__kwdefaults__` dict, then the args tuple and the kwargs dict. -/
def pyDefaultsCallParams : List Ty := [PySem.T.py.Value, PySem.T.py.Value] ++ pyCallParams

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
def findFunc (lm : LModule PySem.model.at) (code : Name) : Option (LBody PySem.model.at × Nat) :=
  lm.funcs.zipIdx.find? (·.1.name == code)

/-- **The index of the adapter `f`**: the first function `f` of the adapters' module in `lm`, if it
takes Python's calling convention, as a function that `py.mkClosure[[]]` binds does, and the module
has no function `f.1`; or why it is not. The translator names a second `def` of the name `f.1`
(`Translate.candidate`), which the module then binds instead; the linker refuses two functions of
one name (`adapterIndex_only`). -/
def adapterIndex (lm : LModule PySem.model.at) (f : String) : Except String Nat :=
  match findFunc lm (ModelModules.adapterCode f) with
  | none => .error s!"the adapter {f} is no function of the adapters' module"
  | some (b, i) =>
    if (findFunc lm (.num (ModelModules.adapterCode f) 1)).isSome then
      .error s!"the adapter {f} names more than one function of the adapters' module"
    else if b.params == pyCallParams && b.ret == pyCallRet then .ok i
    else if b.params == pyDefaultsCallParams && b.ret == pyCallRet then
      .error s!"the adapter {f} has a default, which an adapter can't have yet"
    else .error s!"the adapter {f} does not take Python's calling convention"

/-- The function object of the adapter `f`, function `i` of the run's module: the one that
`py.mkClosure[[]]` makes for the function `f` of the adapters' module, with no cells
(`Rules.funcObj`). -/
def adapterObj (i : Nat) (f : String) : Obj Run :=
  let code : FnRef Run [Value, Value] (Except Value Value) := ⟨⟨i, 0, trivial⟩⟩
  ⟨.builtin .function, none, #[],
    .func { code := .plain code, name := f, «module» := Value.ofString ModelModules.adapters,
            freeCells := some #[], classBody := f == "<body>" }⟩

/-- The first object id that the start gives an adapter: the objects of the initial world come
first. -/
def adapterBase : ObjId := (w0 : World Run).store.size

/-- The attribute `ma.2` of the model module `ma.1`, with the index of its adapter. -/
def resolveAttr (lm : LModule PySem.model.at) (ma : String × ModelAttr) :
    Except String (String × ModelAttr × Nat) :=
  return (ma.1, ma.2, ← adapterIndex lm ma.2.adapter)

/-- The world that the start makes from the model modules `rm`, whose attributes in order, each
with its module and its adapter's index, are `fs`: the initial world, with each adapter's function
object, in that order, and the model table of their values. -/
def startWorld (rm : RunModels) (fs : List (String × ModelAttr × Nat)) : World Run :=
  { (w0 : World Run) with
    store := ⟨(w0 : World Run).store.objs ++ (fs.map fun (_, a, i) => adapterObj i a.adapter).toArray⟩
    modules := { (w0 : World Run).modules with
      models := ⟨rm.modules.map (·.1), (fs.zipIdx.map fun ((m, a, _), k) =>
        (m, a.name, Value.model m a.name (adapterBase + k))).toArray⟩ } }

/-- **The world a run of `lm` with the model modules `rm` starts from**: the initial world, with
the function object of each attribute's adapter, in the order of `rm`'s attributes
(`ModelModules.flat`), and the model table of their values; or why the run can't start: `rm` fails
its check, or an adapter is no function of the adapters' module with Python's calling convention.
-/
def modelStart (lm : LModule PySem.model.at) (rm : RunModels) : Except String (World Run) := do
  rm.check
  let fs ← (ModelModules.flat rm.modules).mapM (resolveAttr lm)
  return startWorld rm fs

/-- Whether the object `o` is a function object made by `py.mkClosure` whose code is the adapter
`f`'s in `lm`, with no cells: the function `f` of the adapters' module, as `adapterIndex` finds
it. A function object made by `py.mkClosureWithDefaults` is none. -/
def isAdapterObj (lm : LModule PySem.model.at) (f : String) (o : Obj Run) : Bool :=
  match adapterIndex lm f, o.payload with
  | .ok i, .func { code := .plain c, .. } =>
    o.cls == .builtin .function && c.idx == i && c.captured == 0
  | _, _ => false

/-- **Whether the world `w` binds the model modules `rm` to their adapters in `lm`**: its model
table lists `rm`'s modules, and, for each attribute of `rm` in order, its entry is the attribute of
that module and name whose adapter is an object of `w`'s store that is a function object whose
code is the attribute's named adapter's (`isAdapterObj`). -/
def startBinds (lm : LModule PySem.model.at) (rm : RunModels) (w : World Run) : Bool :=
  let t := w.modules.models
  let flat := ModelModules.flat rm.modules
  t.modules == rm.modules.map (·.1) && t.attrs.size == flat.length &&
    flat.zipIdx.all fun ((m, a), k) => match t.attrs[k]? with
      | some (m', n, .model m'' n' id) =>
        m' == m && n == a.name && m'' == m && n' == a.name &&
          (match w.store.get? id with
            | some o => isAdapterObj lm a.adapter o
            | none => false)
      | _ => false

end

end StrataPython.Dyn.Sem
