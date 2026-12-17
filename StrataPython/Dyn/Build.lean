/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Build
public import StrataPython.Dyn.Env
-- Emitting instructions over `Py.env` needs the signature representation at
-- code-generation time.
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Emitting Python

`PyM` emits a Python function over `Py.env`, on top of `Dyn.Build`.  It carries the
enclosing handler, which every raising operation passes as its `err` successor, and the
function's exit.

The sections below group the operations.

A function body is emitted inside `buildFunc`, which installs the handler that returns a
failure to the caller before the body runs.  Misusing blocks is an error, as in
`Dyn.Build`, and `buildFunc` fails if one was recorded or the function is not well formed.
Block parameters are not decided here: locals stay in cells until ref-to-reg.

Blocks are `BlockRef`s, made by `freshLabel` with their parameters' types, and transfers are
`Target`s made from them, so Lean checks that a jump or a handler passes what its block takes.
The function's exit is a `Target` too, which `emitReturn` and `emitPropagate` leave by.  The
values most emitters give are untyped `ValId`s: `value` claims one is a Python value, where one
is bound into a target or given to a typed emitter, and `Build.run` checks the claim.

An emitter that takes a body to emit, such as `withHandler` or `listComp`, runs it in any
`MonadPy` monad: `PyM` itself, or the translator's `TransM` above it.  `listComp` and the other
comprehension emitters also need `MonadBuild`, which both have.
-/

namespace StrataPython.Dyn.PyBuild

open Strata.Dyn

public section

/-- A typed value of a Python function. -/
abbrev PyVal := Val Py.env

/-- A typed target in a Python function. -/
abbrev PyTarget := Target Py.env

/-- What holds a local: a machine cell (`Py.cell`), or a cell object (`py.CellObj`), as for a
variable that a nested function captures. -/
inductive SlotKind where
  | ref
  | cellObj
  deriving DecidableEq, Repr, Inhabited

/-- The IR type of a slot of kind `k`. -/
def SlotKind.type : SlotKind → TypeExpr Py.env
  | .ref => Py.cell
  | .cellObj => Py.CellObj

/-- The slot of a local: the value that holds it, and its kind. -/
structure Slot where
  id : ValId
  kind : SlotKind
  deriving Inhabited

/-- What Python carries on top of the generic builder. -/
structure Frame where
  /-- Where a failing operation transfers, which takes the exception.  Never absent:
  `buildFunc` installs a handler that returns the failure to the caller before the body is
  emitted.  It may bind arguments of its block before the exception. -/
  handler : PyTarget [Py.Value]
  /-- The function's exit, which returns a `Py.failing`. -/
  exit : PyTarget [Py.failing]
  /-- The slot holding each local in scope. -/
  locals : Build.StrMap Slot := ∅
  /-- The namespace dict of a module, by the module's name, that the function's `start` block
  gets with `py.moduleDict` for its global writes. -/
  moduleDict : Option (String × ValId) := none

/-- Emitting a Python function, with `α` the annotation a front end threads through —
`Info` in the translator, `Unit` in a test. -/
abbrev PyM (α : Type) := StateT Frame (BuildM Py.env α)

/-- The Python value `v`.  Lean does not check that `v` is one: the emitters give untyped
ids. -/
@[inline] def value (v : ValId) : PyVal Py.Value := Val.ofId Py.Value v

/-- A monad that emits Python by running `PyM α`: `PyM α` itself, or a reader or state layer
over one, such as the translator's `TransM`. -/
class MonadPy (α : outParam Type) (m : Type → Type) where
  /-- Run a `PyM` action. -/
  liftPy {β : Type} : PyM α β → m β

export MonadPy (liftPy)

variable {α β : Type} {m : Type → Type}

instance : MonadPy α (PyM α) := ⟨id⟩

instance {ρ : Type} [MonadPy α m] : MonadPy α (ReaderT ρ m) := ⟨fun x _ => liftPy x⟩

instance {σ : Type} [Monad m] [MonadPy α m] : MonadPy α (StateT σ m) :=
  ⟨fun x s => do return (← liftPy x, s)⟩

/-! ## The enclosing handler -/

/-- Where a failing operation currently reports: the `err` successor a raising operation
takes. -/
def handler : PyM α (PyTarget [Py.Value]) := (·.handler) <$> get

/-- The enclosing handler, as a raising operation's `err` successor, with a misuse recorded if
it is an exit that does not leave the innermost open body. -/
def checkedHandler : PyM α Target.Raw := do Build.checkedTarget (α := α) (← handler)

/-- The enclosing handler with the exception `e` passed: where raising `e` transfers. -/
def raiseTo (e : ValId) : PyM α (PyTarget []) := do
  return (← handler).bind (value e)

/-- Emit `act` with failures going to `k`, restoring the old handler afterwards, so handlers
nest as `try`s do. -/
def withHandlerTo [Monad m] [MonadPy α m] (k : PyTarget [Py.Value]) (act : m β) : m β := do
  let saved ← liftPy (handler (α := α))
  liftPy (modify ({ · with handler := k }) : PyM α Unit)
  let r ← act
  liftPy (modify ({ · with handler := saved }) : PyM α Unit)
  return r

/-- Emit `act` with failures going to the block `l`, which takes only the exception. -/
def withHandler [Monad m] [MonadPy α m] (l : BlockRef Py.env [Py.Value]) (act : m β) : m β :=
  withHandlerTo l.goto act

/-! ## Annotations

Every emitter below takes an optional annotation; without one it uses the default the
builder carries.  `Build.withInfo` is how a translator sets that default once for everything a
source construct emits. -/

/-- The annotation to use: `info` if given, the current default otherwise. -/
def resolveInfo (info : Option α) : PyM α α := Build.resolveInfo (env := Py.env) info

/-- Emit the base constant `c`, named after `name`. -/
def emitConst (name : Name) (c : Const) (info : Option α := none) : PyM α ValId :=
  Build.emitConst (env := Py.env) name c info

/-! ## Operations

One emitter per result type and failure behaviour.  Every Python operation but the two closure
instructions, `py.mkClosure` and `py.mkClosureWithDefaults`, is monomorphic, so `typeArgs` is
`ta[]`, which `infer_type_args` fills in; the builder `mkClosure` gives their type arguments. -/

/-- An operation that cannot fail and produces a Python value. -/
def emitTotal {isig : InsnSig Py.env} (name : Name) (r : InsnRef Py.env isig)
    (args : Array ValId) (info : Option α := none)
    (typeArgs : TypeArgsOf r (some Py.Value) := by infer_type_args) : PyM α ValId :=
  Build.emitApply name Py.Value r args (info := info) (typeArgs := typeArgs)

/-- A raising operation producing a Python value: its `err` successor is the enclosing
handler. -/
def emitFailing {isig : InsnSig Py.env} (name : Name) (r : InsnRef Py.env isig)
    (args : Array ValId) (info : Option α := none)
    (typeArgs : TypeArgsOf r (some Py.Value) := by infer_type_args) : PyM α ValId := do
  Build.emitApply name Py.Value r args #[← checkedHandler] (info := info) (typeArgs := typeArgs)

/-- An operation that cannot fail and only acts: its result is `()`. -/
def emitEffect {isig : InsnSig Py.env} (name : Name) (r : InsnRef Py.env isig)
    (args : Array ValId) (info : Option α := none)
    (typeArgs : TypeArgsOf r (some Base.Unit) := by infer_type_args) : PyM α ValId :=
  Build.emitApply name Base.Unit r args (info := info) (typeArgs := typeArgs)

/-- A raising operation that only acts: its result is `()`, and its `err` successor is the
enclosing handler. -/
def emitActing {isig : InsnSig Py.env} (name : Name) (r : InsnRef Py.env isig)
    (args : Array ValId) (info : Option α := none)
    (typeArgs : TypeArgsOf r (some Base.Unit) := by infer_type_args) : PyM α ValId := do
  Build.emitApply name Base.Unit r args #[← checkedHandler] (info := info) (typeArgs := typeArgs)

/-- An operation producing a base `Bool`, which is what a `branch` takes. -/
def emitTest {isig : InsnSig Py.env} (name : Name) (r : InsnRef Py.env isig)
    (args : Array ValId) (info : Option α := none)
    (typeArgs : TypeArgsOf r (some Base.Bool) := by infer_type_args) : PyM α ValId :=
  Build.emitApply name Base.Bool r args (info := info) (typeArgs := typeArgs)

/-- `bool(v)`: the base `Bool` a `branch` takes.  It can fail — `__bool__` and `__len__`
are arbitrary code — so its `err` successor is the enclosing handler. -/
def truthy (v : ValId) (info : Option α := none) : PyM α ValId := do
  Build.emitApply (env := Py.env) (.str .base "cond") Base.Bool Py.truthy.ref #[v]
    #[← checkedHandler] (info := info)

/-- Whether the exception `exc` matches `except type`: the base `Bool` a `branch` takes.  It
fails for a `type` that is not an exception class, so its `err` successor is the enclosing
handler. -/
def excMatch (exc type : ValId) (info : Option α := none) : PyM α ValId := do
  Build.emitApply (env := Py.env) (.str .base "match") Base.Bool Py.excMatch.ref #[exc, type]
    #[← checkedHandler] (info := info)

/-! ## Literals

Each is a base constant and the operation that boxes it. -/

def intLit (i : Int) (info : Option α := none) : PyM α ValId := do
  emitTotal (.str .base "int") Py.intLit.ref #[← emitConst (.str .base "c") (.int i) info] info

def floatLit (f : Float) (info : Option α := none) : PyM α ValId := do
  emitTotal (.str .base "float") Py.floatLit.ref
      #[← emitConst (.str .base "c") (.float f) info] info

def strLit (s : String) (info : Option α := none) : PyM α ValId := do
  emitTotal (.str .base "str") Py.strLit.ref #[← emitConst (.str .base "c") (.str s) info] info

def boolLit (b : Bool) (info : Option α := none) : PyM α ValId := do
  emitTotal (.str .base "bool") Py.boolLit.ref #[← emitConst (.str .base "c") (.bool b) info] info

def bytesLit (s : String) (info : Option α := none) : PyM α ValId := do
  emitTotal (.str .base "bytes") Py.bytesLit.ref #[← emitConst (.str .base "c") (.str s) info] info

def noneLit (info : Option α := none) : PyM α ValId := emitTotal (.str .base "none") Py.noneLit.ref
    #[] info

def ellipsisLit (info : Option α := none) : PyM α ValId :=
  emitTotal (.str .base "ellipsis") Py.ellipsisLit.ref #[] info

/-! ## Blocks and values

`Dyn.Build`'s operations, at `Py.env`. -/

/-- The stem of the values named after the Python name `x`: the one segment `x`. -/
def stem (x : String) : Name := .str .base x

/-- The stem of the cell holding the Python name `x`: the two segments `x` and `cell`. -/
def cellStem (x : String) : Name := .str (stem x) "cell"

/-- A block not yet emitted, taking values of types `ps`: `base.n`. -/
def freshLabel (ps : List (TypeExpr Py.env) := []) (base : String := Build.blockBase) :
    PyM α (BlockRef Py.env ps) :=
  Emit.freshLabel ps base

/-- Open the block `l`, which takes nothing.  With `info`, the block carries that annotation.
Opening a block while another is open is an error. -/
def startBlock (l : BlockRef Py.env []) (info : Option α := none) : PyM α Unit :=
  discard <| Emit.startBlock l (info := info)

/-- Open the block `l`, which takes one value, named after `name`, and hand back that value: a
handler's exception, a join's result. -/
def startBlockWith {t : TypeExpr Py.env} (l : BlockRef Py.env [t]) (name : Name) :
    PyM α (PyVal t) :=
  Emit.startBlock₁ l name

/-- Whether a block is open, so that instructions can be emitted. -/
def isOpen : PyM α Bool := do return (← getThe (Build.State Py.env α)).body.label.isSome

/-- Close the open block with `jump k`. -/
def jump (k : PyTarget []) (info : Option α := none) : PyM α Unit := do
  Emit.jump k info

/-- Close the open block with `branch cond t f`. -/
def branch (cond : ValId) (t f : PyTarget []) (info : Option α := none) : PyM α Unit := do
  Emit.branch (Val.ofId Base.Bool cond) t f info

/-- Close the open block with `unreachable`. -/
def unreachable (info : Option α := none) : PyM α Unit :=
  Build.unreachable (env := Py.env) info

/-! ## Attributes -/

/-- `obj.name`, which can raise. -/
def getAttr (obj : ValId) (name : String) (info : Option α := none) : PyM α ValId := do
  emitFailing (stem name) Py.attr.ref #[obj, ← emitConst (.str .base "attr") (.str name) info]
    info

/-- `obj.name = val`, which can raise. -/
def setAttr (obj : ValId) (name : String) (val : ValId) (info : Option α := none) :
    PyM α ValId := do
  emitActing (stem name) Py.setAttr.ref
    #[obj, ← emitConst (.str .base "attr") (.str name) info, val] info

/-- `del obj.name`, which can raise. -/
def delAttr (obj : ValId) (name : String) (info : Option α := none) : PyM α ValId := do
  emitActing (stem name) Py.delAttr.ref #[obj, ← emitConst (.str .base "attr") (.str name) info]
    info

/-! ## Closures

A code pointer is a constant naming a function of the *module*, at the function's code type;
a closure pairs it with the cells it captures.  A module-level function is the case with no
cells. -/

/-- The code type of a translated Python function taking `params`: `base.Fn params failing`. -/
def codeType (params : Array (TypeExpr Py.env)) : TypeExpr Py.env :=
  Base.Fn (TypeList.ofTypes params) Py.failing

/-- Emit a code pointer to `target`, a function the module defines that takes `params`: the
constant `.func target`, at its code type, which `py.mkClosure` and `py.mkClosureWithDefaults`
take. -/
def emitFunc (target : Name) (params : Array (TypeExpr Py.env)) (info : Option α := none) :
    PyM α ValId :=
  Build.emitFunc (env := Py.env) target (codeType params) info

/-- The closure instruction `r` on `code`, the constants `name` and `module`, the operands `extra`
and the cells `cells`, of the types `cellTypes`, which are `r`'s type argument. -/
private def emitClosure {isig : InsnSig Py.env} (r : InsnRef Py.env isig) (code : ValId)
    (cellTypes : Array (TypeExpr Py.env)) (cells extra : Array ValId) (name module : String)
    (info : Option α) : PyM α ValId := do
  let ta? ← Build.checkTypeArgs (env := Py.env) (α := α) (type := some Py.Value) r
    #[.list (.ofTypes cellTypes)]
  let n ← emitConst (.str .base "name") (.str name) info
  let m ← emitConst (.str .base "module") (.str module) info
  emitTotal (.str .base "clo") r (#[code, n, m] ++ extra ++ cells) info
    (typeArgs := match ta? with | some ta => .given ta | none => .infer)

/-- A callable value named `name` in the module `module`: the code, a pointer to a function that
takes the cells, of the types `cellTypes`, then `args` and `kwargs`, and the cells it captures.
With `dfl = some (defaults, kwdefaults)`, the function object keeps its `__defaults__` `defaults`
(a tuple or `None`) and its `__kwdefaults__` `kwdefaults` (a dict or `None`), and `code` takes the
cells, then those two, then `args` and `kwargs` (`py.mkClosureWithDefaults`). -/
def mkClosure (code : ValId) (cellTypes : Array (TypeExpr Py.env)) (cells : Array ValId)
    (name module : String) (info : Option α := none) (dfl : Option (ValId × ValId) := none) :
    PyM α ValId :=
  match dfl with
  | some (d, kd) =>
    emitClosure Py.mkClosureWithDefaults.ref code cellTypes cells #[d, kd] name module info
  | none => emitClosure Py.mkClosure.ref code cellTypes cells #[] name module info

/-- A callable value for a module-level function named `name` in `module`, which takes `args`
and `kwargs` and captures nothing. -/
def funcValue (target : Name) (name module : String) (info : Option α := none) :
    PyM α ValId := do
  mkClosure (← emitFunc target #[Py.Value, Py.Value] info) #[] #[] name module info

/-! ## Locals

A local lives in a slot: a machine cell, or a cell object if a nested function captures it.  An
assignment writes the slot and a read reads it.  A machine cell holds `undef` and a cell object
is empty until the first assignment, so a read before assignment can be checked. -/

/-- The slot of a local in scope, if it is one. -/
def cellOf? (name : String) : PyM α (Option Slot) := (·.locals.find? name) <$> get

/-- A fresh cell holding `v`, named after `name`. -/
def newCell (name : Name) (v : ValId) (info : Option α := none) : PyM α ValId :=
  Build.emitApply (env := Py.env) name Py.cell Base.refNew.ref #[v] (info := info)

/-- Make a slot of kind `kind` for `name`, without a value, and record it: a machine cell holding
"not yet assigned", or an empty cell object. -/
def declareLocal (name : String) (kind : SlotKind := .ref) (info : Option α := none) :
    PyM α Slot := do
  let id ← match kind with
    | .ref =>
      let nameConst ← emitConst (.str .base "n") (.str name) info
      let undef ← emitTotal (stem name) Py.undef.ref #[nameConst] info
      newCell (cellStem name) undef info
    | .cellObj =>
      Build.emitApply (env := Py.env) (cellStem name) Py.CellObj Py.mkCell.ref #[] (info := info)
  let slot := { id, kind }
  modify fun e => { e with locals := e.locals.insert name slot }
  return slot

/-- Record `slot`, a captured slot the function takes as a parameter, as the slot of `name`. -/
def captureCell (name : String) (slot : Slot) : PyM α Unit :=
  modify fun e => { e with locals := e.locals.insert name slot }

/-- Read a cell.  `name` is only what the result is called. -/
def readCell (cell : ValId) (name : Name) (info : Option α := none) : PyM α ValId :=
  Build.emitApply (env := Py.env) name Py.Value Base.refGet.ref #[cell] (info := info)

/-- Write a cell. -/
def writeCell (cell : ValId) (v : ValId) (info : Option α := none) : PyM α ValId :=
  Build.emitApply (env := Py.env) (.str .base "set") Base.Unit Base.refSet.ref #[cell, v]
    (info := info) (typeArgs := ta[Py.Value])

/-- Read the slot `slot`; an empty cell object reads as an unassigned value.  `name` is only what
the result is called. -/
def readSlot (slot : Slot) (name : Name) (info : Option α := none) : PyM α ValId :=
  match slot.kind with
  | .ref => readCell slot.id name info
  | .cellObj => Build.emitApply (env := Py.env) name Py.Value Py.cellGet.ref #[slot.id] (info := info)

/-- Write `v` to the slot `slot`. -/
def writeSlot (slot : Slot) (v : ValId) (info : Option α := none) : PyM α ValId :=
  match slot.kind with
  | .ref => writeCell slot.id v info
  | .cellObj => emitEffect (.str .base "set") Py.cellSet.ref #[slot.id, v] info

/-- Unassign the slot `slot` of the local `name`: write "not yet assigned" to a machine cell, and
empty a cell object. -/
def clearSlot (slot : Slot) (name : String) (info : Option α := none) : PyM α ValId :=
  match slot.kind with
  | .ref => do
    let nameConst ← emitConst (.str .base "n") (.str name) info
    writeCell slot.id (← emitTotal (stem name) Py.undef.ref #[nameConst] info) info
  | .cellObj => emitEffect (.str .base "del") Py.cellDel.ref #[slot.id] info

/-! ## Declarations

An annotation that CPython never evaluates, as a verification instruction that carries it as
text: on the slot of a local or a captured variable, on an attribute, on an item, or on a
global. -/

/-- The declaration that every value stored into the slot `slot` is an `ann`: `base.declareCell`
of a machine cell, `py.declareCell` of a cell object. -/
def declareSlot (slot : Slot) (ann : String) (info : Option α := none) : PyM α ValId := do
  let a ← emitConst (.str .base "ann") (.str ann) info
  match slot.kind with
  | .ref =>
    Build.emitApply (env := Py.env) (.str .base "decl") Base.Unit Base.declareCell.ref #[slot.id, a]
      (info := info) (typeArgs := ta[Py.Value])
  | .cellObj =>
    Build.emitApply (env := Py.env) (.str .base "decl") Base.Unit Py.declareCell.ref #[slot.id, a]
      (info := info)

/-- `py.declareAttr`: every value stored into the attribute `name` of `obj` is an `ann`. -/
def declareAttr (obj : ValId) (name ann : String) (info : Option α := none) : PyM α ValId := do
  let n ← emitConst (.str .base "n") (.str name) info
  let a ← emitConst (.str .base "ann") (.str ann) info
  Build.emitApply (env := Py.env) (.str .base "decl") Base.Unit Py.declareAttr.ref #[obj, n, a] (info := info)

/-- `py.declareSubscript`: every value stored into the item `key` of `obj` is an `ann`. -/
def declareSubscript (obj key : ValId) (ann : String) (info : Option α := none) :
    PyM α ValId := do
  let a ← emitConst (.str .base "ann") (.str ann) info
  Build.emitApply (env := Py.env) (.str .base "decl") Base.Unit Py.declareSubscript.ref #[obj, key, a]
    (info := info)

/-- `py.declareGlobal`: every value stored into the global `name` of `module` is an `ann`. -/
def declareGlobal (module name ann : String) (info : Option α := none) : PyM α ValId := do
  let m ← emitConst (.str .base "m") (.str module) info
  let n ← emitConst (.str .base "n") (.str name) info
  let a ← emitConst (.str .base "ann") (.str ann) info
  Build.emitApply (env := Py.env) (.str .base "decl") Base.Unit Py.declareGlobal.ref #[m, n, a] (info := info)

/-! ## Globals and imports

A global is an entry of its module's namespace dict, which `py.moduleDict` gives: a write is
`py.setItem` on the dict with a `py.strLit` key, and `del` is `py.delItem`.  `loadGlobal` reads a
name, falling back to the builtins; `requireGlobal` reads the dict's entry without that
fallback. -/

/-- `py.moduleDict` of `module`, at the current point. -/
def emitModuleDict (module : String) (info : Option α := none) : PyM α ValId := do
  let m ← emitConst (.str .base "m") (.str module) info
  emitTotal (.str .base "globals") Py.moduleDict.ref #[m] info

/-- Get the namespace dict of `module` at the current point and keep it as the frame's, for the
global writes that follow. -/
def recordModuleDict (module : String) (info : Option α := none) : PyM α Unit := do
  let d ← emitModuleDict module info
  modify fun f => { f with moduleDict := some (module, d) }

/-- The namespace dict of `module`: the frame's, if it has the dict of `module`, else a new
`py.moduleDict` at the current point. -/
def moduleDict (module : String) (info : Option α := none) : PyM α ValId := do
  if let some (m, d) := (← get).moduleDict then
    if m == module then return d
  emitModuleDict module info

/-- The entry `name` of the namespace dict of `module`, or `undef` if it has none. -/
def globalItem (module name : String) (info : Option α := none) : PyM α ValId := do
  let d ← moduleDict module info
  let key ← strLit name info
  let n ← emitConst (.str .base "n") (.str name) info
  let miss ← emitTotal (stem name) Py.undef.ref #[n] info
  emitFailing (stem name) Py.getOptionalItem.ref #[d, key, miss] info

/-- The global `name`'s value, raising `NameError` if it is unassigned, without the builtins
fallback.  Reads use `loadGlobal`. -/
def requireGlobal (module name : String) (info : Option α := none) : PyM α ValId := do
  let v ← globalItem module name info
  let n ← emitConst (.str .base "name") (.str name) info
  let excType ← emitConst (.str .base "e") (.str "NameError") info
  let msg ← emitConst (.str .base "msg") (.str s!"name '{name}' is not defined") info
  emitFailing (stem name) Py.requireDefined.ref #[v, n, excType, msg] info

/-- Read the name `name` in `module`: its global, else its builtin, else `NameError`. -/
def loadGlobal (module name : String) (info : Option α := none) : PyM α ValId := do
  let m ← emitConst (.str .base "m") (.str module) info
  let n ← emitConst (.str .base "n") (.str name) info
  emitFailing (stem name) Py.loadGlobal.ref #[m, n] info

/-- Write the global `name` of `module`: `py.setItem` on the module's dict. -/
def writeGlobal (module name : String) (v : ValId) (info : Option α := none) :
    PyM α ValId := do
  let d ← moduleDict module info
  let key ← strLit name info
  emitActing (.str .base "store") Py.setItem.ref #[d, key, v] info

/-- The module object for `module`, a fully qualified name, imported if need be. -/
def importModule (module : String) (info : Option α := none) : PyM α ValId := do
  emitFailing (.str .base "mod") Py.importModule.ref
      #[← emitConst (.str .base "m") (.str module) info] info

/-- `from module import name`, read once. -/
def importFrom (module name : String) (info : Option α := none) : PyM α ValId := do
  let m ← emitConst (.str .base "m") (.str module) info
  let n ← emitConst (.str .base "n") (.str name) info
  emitFailing (stem name) Py.importFrom.ref #[m, n] info

/-! ## Comprehensions

A comprehension is one `py.listComp`, `py.setComp` or `py.dictComp`, nesting `py.compFor`,
`py.compIf` and one addition (`py.compAppend`, `py.compAdd`, `py.compStore`), as
`CompShape.check` requires.  Every region below is `raising`: failures inside go to the
region's own handler, which returns them as `error`, and the operation that owns the region
sends them to the enclosing handler. -/

section
-- `let%`.
open Strata.Dyn.Emit

/-- The body of a `raising res` region that leaves by `exit`.  `body` emits it, with failures
going to the region's own handler, which returns them as `error` and is emitted only if
something fails to it.  If `body` leaves a block open, `close` ends it with what `body`
gave. -/
private def raisingBody [Monad m] [MonadPy α m] [MonadBuild Py.env α m] {res : TypeExpr Py.env}
    {β : Type} (exit : PyTarget [Py.raising res]) (body : m β) (close : β → m Unit) :
    m Unit := do
  let propagate ← Emit.freshLabel [Py.Value] "propagate"
  let b ← withHandler propagate body
  if ← liftPy (isOpen (α := α)) then close b
  if Build.Body.targets (← liftPy (getThe (Build.State Py.env α) : PyM α _)).body
      propagate.label then
    let raised ← Emit.startBlock₁ propagate (stem "exc")
    let% exc ← Base.Except.error raised
    Emit.ret exit exc

/-- Leave a `raising res` region by `exit` with `ok v`. -/
private def retOk [Monad m] [MonadBuild Py.env α m] {res : TypeExpr Py.env}
    (exit : PyTarget [Py.raising res]) (v : PyVal res) : m Unit := do
  let% ok ← Base.Except.ok v
  Emit.ret exit ok

/-- Leave a `raising Unit` region by `exit` with `ok ()`. -/
private def retUnit [Monad m] [MonadBuild Py.env α m]
    (exit : PyTarget [Py.raising Base.Unit]) : m Unit := do
  let% unit ← Base.Unit.unit
  retOk exit unit

/-- A `raising Unit` region that leaves by `exit`: `body` emits it, and if `body` leaves a
block open, the region returns `ok ()` from it. -/
private def unitBody [Monad m] [MonadPy α m] [MonadBuild Py.env α m]
    (exit : PyTarget [Py.raising Base.Unit]) (body : m Unit) : m Unit :=
  raisingBody exit body fun () => retUnit exit

/-- `py.listComp iterable`: `each` emits the region for one item, given the accumulator and
the item.  The operation's `err` successor is the enclosing handler.  Returns the list. -/
def listComp [Monad m] [MonadPy α m] [MonadBuild Py.env α m] (iterable : ValId)
    (each : ValId → ValId → m Unit) (info : Option α := none) : m ValId := do
  let h ← liftPy (handler (α := α))
  let r ← Py.listComp (value iterable)
    (fun out item exit => unitBody exit (each out.id item.id))
    h info (result := stem "list")
  return r.id

/-- `py.setComp iterable`, as `listComp`. -/
def setComp [Monad m] [MonadPy α m] [MonadBuild Py.env α m] (iterable : ValId)
    (each : ValId → ValId → m Unit) (info : Option α := none) : m ValId := do
  let h ← liftPy (handler (α := α))
  let r ← Py.setComp (value iterable)
    (fun out item exit => unitBody exit (each out.id item.id))
    h info (result := stem "set")
  return r.id

/-- `py.dictComp iterable`, as `listComp`. -/
def dictComp [Monad m] [MonadPy α m] [MonadBuild Py.env α m] (iterable : ValId)
    (each : ValId → ValId → m Unit) (info : Option α := none) : m ValId := do
  let h ← liftPy (handler (α := α))
  let r ← Py.dictComp (value iterable)
    (fun out item exit => unitBody exit (each out.id item.id))
    h info (result := stem "dict")
  return r.id

/-- `py.compFor iterable`: a `for` clause after the first.  `each` emits the region for one
item. -/
def compFor [Monad m] [MonadPy α m] [MonadBuild Py.env α m] (iterable : ValId)
    (each : ValId → m Unit) (info : Option α := none) : m Unit := do
  let h ← liftPy (handler (α := α))
  discard <| Py.compFor (value iterable)
    (fun item exit => unitBody exit (each item.id))
    h info (result := stem "for")

/-- `py.compIf`: `cond t f` emits the tests, ending every path by a transfer to `t` (all
passed) or `f` (one failed); the `cond` region then returns `true` from `t` and `false` from
`f`.  `rest` emits the `then` region: the rest of the comprehension. -/
def compIf [Monad m] [MonadPy α m] [MonadBuild Py.env α m]
    (cond : PyTarget [] → PyTarget [] → m Unit) (rest : m Unit) (info : Option α := none) :
    m Unit := do
  let h ← liftPy (handler (α := α))
  let c (exit : PyTarget [Py.raising Base.Bool]) : m Unit := raisingBody exit (do
      let t ← Emit.freshLabel [] "true"
      let f ← Emit.freshLabel [] "false"
      cond t.goto f.goto
      for (l, b) in [(t, true), (f, false)] do
        liftPy (startBlock (α := α) l)
        let v ← liftPy (emitConst (α := α) (stem (toString b)) (.bool b))
        retOk exit (Val.ofId Base.Bool v)) fun () => pure ()
  discard <| Py.compIf c (unitBody · rest) h info
    (result := stem "if")

/-- An `elt`, `key` or `value` region that leaves by `exit`: `body` emits the expression and
gives its value. -/
private def valueBody [Monad m] [MonadPy α m] [MonadBuild Py.env α m]
    (exit : PyTarget [Py.raising Py.Value]) (body : m ValId) : m Unit :=
  raisingBody exit body fun v => retOk exit (value v)

/-- `py.compAppend out`, with `elt` emitting the element. -/
def compAppend [Monad m] [MonadPy α m] [MonadBuild Py.env α m] (out : ValId) (elt : m ValId)
    (info : Option α := none) : m Unit := do
  let h ← liftPy (handler (α := α))
  discard <| Py.compAppend (Val.ofId Py.ListAcc out) (valueBody · elt) h info
    (result := stem "append")

/-- `py.compAdd out`, with `elt` emitting the element. -/
def compAdd [Monad m] [MonadPy α m] [MonadBuild Py.env α m] (out : ValId) (elt : m ValId)
    (info : Option α := none) : m Unit := do
  let h ← liftPy (handler (α := α))
  discard <| Py.compAdd (Val.ofId Py.SetAcc out) (valueBody · elt) h info
    (result := stem "add")

/-- `py.compStore out`, with `key` and `value` emitting the key and the value. -/
def compStore [Monad m] [MonadPy α m] [MonadBuild Py.env α m] (out : ValId)
    (key value : m ValId) (info : Option α := none) : m Unit := do
  let h ← liftPy (handler (α := α))
  discard <| Py.compStore (Val.ofId Py.DictAcc out) (valueBody · key) (valueBody · value) h
    info (result := stem "store")

end

/-! ## Completions

How a block that a `finally` protects finished, as a value.  A `finally` body is emitted
once, takes the pending completion as its parameter, and ends by dispatching on it; `Py`'s
module docstring shows the shape. -/

/-- A `normal` completion. -/
def compNormal (info : Option α := none) : PyM α (PyVal Py.Completion) :=
  Py.Completion.completionNormal (result := some (.str .base "comp")) (info := info)

/-- A `return` completion of `v`. -/
def compReturn (v : ValId) (info : Option α := none) : PyM α (PyVal Py.Completion) :=
  Py.Completion.completionReturn (value v) (result := some (.str .base "comp")) (info := info)

/-- A `raise` completion of `e`. -/
def compRaise (e : PyVal Py.Value) (info : Option α := none) : PyM α (PyVal Py.Completion) :=
  Py.Completion.completionRaise e (result := some (.str .base "comp")) (info := info)

/-- A `break` completion. -/
def compBreak (info : Option α := none) : PyM α (PyVal Py.Completion) :=
  Py.Completion.completionBreak (result := some (.str .base "comp")) (info := info)

/-- A `continue` completion. -/
def compContinue (info : Option α := none) : PyM α (PyVal Py.Completion) :=
  Py.Completion.completionContinue (result := some (.str .base "comp")) (info := info)

/-! ### Dispatching a completion

`py.Completion.case` passes each payload to the successor for its constructor, so a payload
is in scope exactly where it exists. -/

/-- Emit the dispatch for the pending completion `c`, ending the open block.

One `py.Completion.case`, one successor per constructor, in `py.Completion`'s declaration
order.  `onReturn` and `onRaise` each receive their payload; `onNormal`, `onBreak` and
`onContinue` carry nothing. -/
def dispatch (c : PyVal Py.Completion) (onNormal : PyTarget [])
    (onReturn onRaise : PyTarget [Py.Value]) (onBreak onContinue : PyTarget [])
    (info : Option α := none) : PyM α Unit :=
  Py.Completion.case c onNormal onReturn onRaise onBreak onContinue info

/-! ### Dispatching to blocks

`dispatchArms` is `dispatch` with each successor's block, or its target, given with it. -/

/-- What one successor of a dispatch does.  `ps` is its payload's types, and `β` the payload:
a Python value for `return` and `raise`, `Unit` for the others. -/
inductive Arm (m : Type → Type) (ps : List (TypeExpr Py.env)) (β : Type) where
  /-- Go straight to `k`. -/
  | to (k : PyTarget ps)
  /-- A fresh block labelled `base.n`, taking the payload.  `emit` emits its body, given the
  payload, and must finish the block: leaving it open is an error. -/
  | block (base : String) (emit : β → m Unit)
  /-- A fresh block labelled `unreachable.n` that is `unreachable`: a successor that no
  completion reaches. -/
  | unreachable

/-- The successors of a dispatch, one per constructor of `py.Completion`.  `break` and
`continue` default to `unreachable`. -/
structure Arms (m : Type → Type) where
  normal : Arm m [] Unit
  «return» : Arm m [Py.Value] (PyVal Py.Value)
  raise : Arm m [Py.Value] (PyVal Py.Value)
  «break» : Arm m [] Unit := .unreachable
  «continue» : Arm m [] Unit := .unreachable

/-- Where `a` transfers, and what emits its block if it has one, a fresh block that `start`
opens, handing back the payload. -/
def Arm.prepare [Monad m] [MonadPy α m] {ps : List (TypeExpr Py.env)} {β : Type}
    (a : Arm m ps β) (start : BlockRef Py.env ps → m β) : m (PyTarget ps × m Unit) :=
  match a with
  | .to k => pure (k, pure ())
  | .block base emit => do
    let l ← liftPy (freshLabel (α := α) ps base)
    return (l.goto, do emit (← start l))
  | .unreachable => do
    let l ← liftPy (freshLabel (α := α) ps "unreachable")
    return (l.goto, do
      let _ ← start l
      liftPy (PyBuild.unreachable (α := α)))

/-- Emit the dispatch for the completion `c`, ending the open block, then the blocks its
successors emit, in `py.Completion`'s declaration order.  The `return` and `raise` blocks take
their payload, named `val` and `exc`. -/
def dispatchArms [Monad m] [MonadPy α m] (c : PyVal Py.Completion) (arms : Arms m) :
    m Unit := do
  let startWith (name : String) (l : BlockRef Py.env [Py.Value]) : m (PyVal Py.Value) :=
    liftPy (startBlockWith (α := α) l (.str .base name))
  let (normal, emitNormal) ← arms.normal.prepare fun l => liftPy (startBlock (α := α) l)
  let (ret, emitRet) ← arms.return.prepare (startWith "val")
  let (raise, emitRaise) ← arms.raise.prepare (startWith "exc")
  let (brk, emitBrk) ← arms.break.prepare fun l => liftPy (startBlock (α := α) l)
  let (cont, emitCont) ← arms.continue.prepare fun l => liftPy (startBlock (α := α) l)
  liftPy (dispatch (α := α) c normal ret raise brk cont)
  emitNormal
  emitRet
  emitRaise
  emitBrk
  emitCont

/-! ### A protected block, and `try`/`finally` -/

/-- Emit `body` so that it leaves to `k` with a completion however it finishes, `k` being a
block that takes one.

* A failure goes to a fresh block `handlerBase.n`, emitted after `body`, which makes the
  exception a `raise` completion.
* Falling off the end passes a `normal` completion.
* A `return`, `break` or `continue` is `body`'s own: it jumps to `k` with its completion. -/
def protect [Monad m] [MonadPy α m] (k : BlockRef Py.env [Py.Completion]) (body : m Unit)
    (handlerBase : String) : m Unit := do
  let caught ← liftPy (freshLabel (α := α) [Py.Value] handlerBase)
  withHandler caught body
  if ← liftPy (isOpen (α := α)) then
    liftPy (α := α) do jump (k.goto.bind (← compNormal))
  liftPy (α := α) do
    let e ← startBlockWith caught (.str .base "exc")
    jump (k.goto.bind (← compRaise e))

/-- Emit `try: body finally: final` by completion (§7.2 of `docs/PythonToDyn.md`), ending
the open block.

`body fin` is the protected block, under `protect fin`: a failure becomes a `raise`
completion in `finRaise.n`, falling off the end is `normal`, and a `return`, `break` or
`continue` jumps to `fin` with its completion.  `final prev` is the `finally` body, emitted
once in `fin.n`, which takes the pending completion.  It runs after `pushPending`, so on the
exceptional path the pending exception is the one being handled, as in CPython; `prev` is the
one handled before, which every way out of `final` restores with `popExcept`.

* A failure in `final` supersedes the pending completion: `superseded.n` restores `prev`,
  then raises to the handler around the `try`.
* A `return`, `break` or `continue` in `final` is its own, and must restore `prev` itself.
* If `final` finishes normally, `prev` is restored and the pending completion is dispatched
  to the arms `arms fin` gives, which do from outside the `try` what the completion would have
  done.

Returns whether `final` finished normally, so the dispatch was emitted. -/
def tryFinally [Monad m] [MonadPy α m] (body : BlockRef Py.env [Py.Completion] → m Unit)
    (final : ValId → m Unit) (arms : BlockRef Py.env [Py.Completion] → m (Arms m)) : m Bool := do
  let outer ← liftPy (handler (α := α))
  let fin ← liftPy (freshLabel (α := α) [Py.Completion] "fin")
  protect fin (body fin) "finRaise"
  let (pending, prev, superseded) ← liftPy (α := α) do
    let pending ← startBlockWith fin (.str .base "pending")
    let prev ← emitTotal (.str .base "prev") Py.pushPending.ref #[pending.id]
    return (pending, prev, ← freshLabel [Py.Value] "superseded")
  let pop := liftPy (α := α) (discard <| emitEffect (.str .base "pop") Py.popExcept.ref #[prev])
  withHandler superseded (final prev)
  let finished ← liftPy (isOpen (α := α))
  if finished then
    pop
    dispatchArms pending (← arms fin)
  let e ← liftPy (startBlockWith (α := α) superseded (.str .base "exc"))
  pop
  liftPy (jump (α := α) (outer.bind e))
  return finished

/-! ## Leaving a function

A Python function returns `Except Value Value`, so returning a value is `ok` and
propagating a failure is `error`.  Both leave by the function's exit, finishing the open
block. -/

section
-- `let%`.
open Strata.Dyn.Emit

/-- `return v`. -/
def emitReturn (v : ValId) (info : Option α := none) : PyM α Unit := do
  let i ← resolveInfo info
  let% ret : PyVal Py.failing ← Base.Except.ok (value v) (info := some i)
  Emit.ret (← get).exit ret (some i)

/-- `return None`, which is what falling off the end does. -/
def emitReturnNone (info : Option α := none) : PyM α Unit := do
  emitReturn (← noneLit info) info

/-- Return the failure `e` to the caller. -/
def emitPropagate (e : PyVal Py.Value) (info : Option α := none) : PyM α Unit := do
  let i ← resolveInfo info
  let% exc : PyVal Py.failing ← Base.Except.error e (info := some i)
  Emit.ret (← get).exit exc (some i)

end

/-! ## A whole function -/

/-- `buildFuncTyped` below, also returning the result of `body`, on failure too, as
`Build.run` does. -/
def buildFuncTypedWith (name : Name) (params : Array (Name × TypeExpr Py.env)) (info : α)
    (body : Vector ValId params.size → PyM α β) :
    Except (Build.FailedFunc Py.env α β) ({fn : Func Py.env α // fn.WF} × β) :=
  Emit.func name params.toList Py.failing info fun ps exit => do
    let propagate ← Emit.freshLabel [Py.Value] "propagate"
    let frame : Frame := { handler := propagate.goto, exit }
    let (r, _) ← (body (ps.idsVec.cast (by simp))).run frame
    -- The handler, emitted last: it takes the exception and hands it back.
    let exc ← Emit.startBlock₁ propagate (stem "exc")
    let _ ← (emitPropagate exc).run frame
    return r

/-- Emit a Python function whose parameters have the given types, and check it.

`buildFunc` is the form whose parameters are all Python values.  This one also takes
others, such as a closure's captured cells, which arrive as `Ref Value` parameters.

`body` receives the parameters as a `Vector` of the size of `params`, so indexing them with
a literal is checked when it elaborates.  Before `body` runs, the handler is in place: it
takes the exception and returns it to the caller.  `body` must finish every block it opens:
ending with a block open is an error, and so is any other error `Dyn.Build` records.  It
fails with the `Build.FailedFunc` if there is one or the function is not well formed.  The
entry block is labelled `entry.0` and the handler `propagate.0`. -/
def buildFuncTyped (name : Name) (params : Array (Name × TypeExpr Py.env)) (info : α)
    (body : Vector ValId params.size → PyM α Unit) :
    Except (Build.FailedFunc Py.env α Unit) {fn : Func Py.env α // fn.WF} :=
  Prod.fst <$> buildFuncTypedWith name params info body

/-- Emit a Python function, every parameter a Python value, and check it.  `body` receives
the parameters as a `Vector` of the size of `params`. -/
def buildFunc (name : Name) (params : Array String) (info : α)
    (body : Vector ValId params.size → PyM α Unit) :
    Except (Build.FailedFunc Py.env α Unit) {fn : Func Py.env α // fn.WF} :=
  buildFuncTyped name (params.map (stem ·, Py.Value)) info
    fun args => body (args.cast (Array.size_map ..))

/-- The stub of the function `buildFuncTyped name params` would build, `Build.stub` at its
signature. -/
def stubFunc (name : Name) (params : Array (Name × TypeExpr Py.env)) (info : α) :
    {fn : Func Py.env α // fn.WF} :=
  Build.stub name params Py.failing info

end

end StrataPython.Dyn.PyBuild
