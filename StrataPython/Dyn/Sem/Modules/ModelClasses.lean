/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Dyn.Sem.Modules.Dataclasses

set_option autoImplicit false

/-!
# The models' classes

The classes that the models of library modules intern, each with its metaclass and bases
(`ModelClassDecl`), in one registry. Each is made only from its declaration here
(`ModelClassDecl.make`), once per run at its first use, and kept under its module and qualified
name (`modelClassModule`), so a declaration names one object of a run: no other call of
`modelClassWith` makes a model's class. A run may still make other classes of the same name, by
calling a model's metaclass (`typing._TypedDictMeta('Any', (), {})`) or `type`; those are the
run's own classes, not a declaration's, so a proof about a class must show that it is the
interned object, not only that its name is a declaration's.

The registry's facts are theorems in `ModelClassesProps.lean`: each class once, every model's class
in a declaration's tree registered with the metaclass and bases it has there, and each declaration
after its metaclass and bases.
-/

namespace StrataPython.Dyn.Sem.Modules

@[expose] public section

/-- **Every class the models intern**, with the metaclass and the bases it is made with: those of
`typing` and `collections`, of `types`, and of `dataclasses`, each after its metaclass and
bases. -/
def ModelClassDecl.all : Array ModelClassDecl := #[
  finalDecl, notIterableDecl, specialFormDecl, baseGenericAliasDecl, genericAliasDecl,
  specialGenericAliasDecl, tupleTypeDecl, unionGenericAliasDecl, forwardRefDecl, anyMetaDecl,
  anyDecl, typedDictMetaDecl, typedDictDecl, namedTupleMetaDecl, namedTupleDecl, tupleGetterDecl,
  gaDecl, unionDecl,
  frozenErrorDecl, missingTypeDecl, hasFactoryDecl, fieldBaseDecl, paramsDecl, fieldDecl]

/-- The declaration of the model's class `qualname` of the module `mod`, if any. -/
def ModelClassDecl.find? (mod qualname : String) : Option ModelClassDecl :=
  ModelClassDecl.all.find? fun d => d.spec.module == mod && d.spec.qualname == qualname

/-- The declaration in `ds` whose key is `k`, if any. -/
def ModelClassDecl.findIn? (ds : List ModelClassDecl) (k : ModelClassKey) : Option ModelClassDecl :=
  ds.find? (·.key == k)

/-- Whether every model's class in the tree of each declaration of `ds` is a declaration of `ds`
with the shape it has in that tree: the same metaclass and bases, by key. -/
def ModelClassDecl.closedIn (ds : List ModelClassDecl) : Bool :=
  ds.all fun d => d.ref.models.all fun r => (ModelClassDecl.findIn? ds r.key).any (·.ref.shape == r.shape)

/-- Whether each declaration of `ds` comes after the model's classes that are its metaclass and
bases. -/
def ModelClassDecl.orderedIn : (seen : List ModelClassKey) → List ModelClassDecl → Bool
  | _, [] => true
  | seen, d :: ds =>
    ((d.mcls :: d.bases).all fun
      | .builtin _ => true
      | r => seen.contains r.key) && ModelClassDecl.orderedIn (d.key :: seen) ds

end

end StrataPython.Dyn.Sem.Modules
