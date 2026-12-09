/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Modules.Common

set_option autoImplicit false

/-!
# The import of a model module

A source program imports an SDK's module, such as `boto3`, only as a model module of the run
(`RunModels`, `StrataPython/Dyn/ModelModules.lean`). Its hook makes, at its first import, a module
that holds `__name__` and one attribute per name of the module's attribute set: the names that the
program reads from it, each bound to the value that the run's start made for it (`Value.model`),
which the hook reads from the run's model table (`PyReads.modelAttrs`). A call of the attribute
calls its adapter's function object (`Proto.callN`); it may be stored and passed, and it is itself
(`is`), at every read, by the duty of the set's writer to list only a name that the SDK binds to
one object for the run and whose read has no effect (`RunModels`). Every use that inspects it stops with a gap, `is` with any other value included, since the
attribute stands for an SDK's object that the model doesn't know: another attribute may name the
same object, as `boto3.Session` and `boto3.session.Session` do, and so may any other value.

A name outside the attribute set stops with a gap, never `AttributeError`, which the SDK's own
module would not raise: the module lists `__getattr__` among its gapped names, which the module
attribute read turns into a gap on a missing name. A write to an attribute, by `setattr` or by
`object.__setattr__`, stops with a gap, as for every module (`Proto.genericSetAttr`). A dotted
model module is its package's attribute once imported (`Proto.getAttrCore`), as the set's writer
lists one only if the package binds it so for the whole run. The import charges no frames, as
`pyhard`'s, and runs none of the SDK module's own body: the SDK counts as imported before the
program starts.

The hooks are a function of the run's model modules (`modelImports`), which `Assembly.implsWith`
joins after every fixed piece, so a model module never shadows `typing`, `dataclasses` or
`pyhard`. Their lemmas are in `ModelImportsProps.lean`.
-/

namespace StrataPython.Dyn.Sem.Modules

open Proto

@[expose] public section

section
variable {m : Type → Type 1} {V : Type}

/-- **`import module`** of the model module `module`: the module, made at its first import, whose
attributes are `__name__` and each of the module's attributes in the run's model table, bound to
its value there. -/
def importModel [PyWrites m V] [PyNew m V] (module : String) (_self _args _kwargs : V) : m V := do
  let some own ← PyReads.modelAttrs module |
    PyPure.modelInvariant s!"the import hook of {module}, which is no model module of the run"
  let mod ← PyPure.allocObj (PyPure.imm (m := m) (.builtin .module))
    (.module module #["__getattr__"] true (("__name__", strValue (m := m) module) :: own.toList).toArray)
  PyReads.moduleAdd module mod
  pure mod

end

/-- **The rules of the model modules `modules`**: each one's import. -/
def modelImports (modules : Array String) : Impls where
  method
    | .module, n => match modules.find? (importHook · == n) with
      | some module => some fun {_} {_} [_] [_] => importModel module
      | none => none
    | _, _ => none

end

end StrataPython.Dyn.Sem.Modules
