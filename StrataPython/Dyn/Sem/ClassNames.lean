/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.PyCoreEnv
public import StrataPython.Dyn.Sem.Concrete
public import StrataPython.Dyn.Sem.Proto.Lookup

set_option autoImplicit false

/-!
# The class a name denotes

A typed class test names its classes by strings (`pyc.typeIs`): a builtin class by its name, a
model's class by its module and name. `classDenoted` is the one function that says which class
object such a name denotes in a state, or why it denotes none. It is generic in the monad that
reads the state (`ClassReads`), so that each reader of a class name is this definition at its own
monad; the instance at the rule monad, which the typed environment's rules read, is here.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn.Exec (Store Decode)

@[expose] public section

/-- What `classDenoted` reads of a state. -/
class ClassReads (m : Type → Type 1) where
  /-- The run's model table. -/
  modelTable : m ModelTable
  /-- The entry `name` of the namespace dict of the translated module `module`, if it has one
  whose value is not `undef` (`PyReads.globalGet`). -/
  globalGet : String → String → m (Option Value)
  /-- What the run's model table registers `v` as, if `v` is an object (`ModelTable.objIn?`). -/
  registered : Value → m (Option ModelObj)
  /-- Whether `v` is a class (`Proto.isType`). -/
  isType : Value → m Bool
  /-- `v` as an immediate (`PyPure.immView`). -/
  immView : Value → m (Option (Imm Value))
  /-- Whether the class `a` is a subclass of the class `b` (`Proto.isSubclass`). -/
  isSubclass : Value → Value → m Bool

/-- **The class object that `n` names**, as `pyc.typeIs` names one, or why it names none: a builtin
class by its name; a model's class `module.name` of a model module of the run, the run's class of
that name (`ModelTable.classRow?`), never a global of the module, which a program may bind; any
other model's class `module.name`, the global `name` of `module` where it holds a class that is
neither a builtin class nor a metaclass, as Core tests a model's class on an instance, not on a
builtin's value or a class. The run's class is neither: the start made it of `type`, with one base,
so a global that holds it names it, by the registered facts (`ClassReads.registered`). -/
def classDenoted {m : Type → Type 1} [Monad m] [ClassReads m] (n : String) :
    m (Except String Value) := do
  let noClass : Except String Value := .error s!"{n} names no class"
  match PyCoreEnv.ClassName.parse n with
  | none => return noClass
  | some (.builtin b) => return ((PyCoreEnv.builtinNamed? b).map .builtin).elim noClass .ok
  | some (.model module name) =>
    let t ← ClassReads.modelTable
    if t.modules.contains module then
      return ((t.classRow? module name).map (.obj ·.cls)).elim noClass .ok
    let some c ← ClassReads.globalGet module name | return noClass
    -- A global that holds a class of the run, or an instance of one, by the registered facts.
    if let some k ← ClassReads.registered c then return if k matches .cls _ then .ok c else noClass
    if !(← ClassReads.isType c) then return noClass
    if (← ClassReads.immView c) matches some (.builtin _) then
      return .error s!"the model's class {n} is a builtin class"
    if ← ClassReads.isSubclass c (.builtin .type) then
      return .error s!"the model's class {n} is a metaclass"
    return .ok c

/-- The reads at the rule monad: the Python semantics' own. -/
instance {σ : Type} [Store σ] [Decode σ] : ClassReads (PyM σ .reads true) where
  modelTable := Prim.modelTable
  globalGet := PyReads.globalGet
  registered := Prim.modelObjOf?
  isType := Proto.isType
  immView := PyPure.immView
  isSubclass := Proto.isSubclass

end

end StrataPython.Dyn.Sem
