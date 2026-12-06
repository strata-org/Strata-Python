/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

-- Every model module, so that the walk below sees each declaration and each call that makes a class.
import StrataPython.Dyn.Sem.Assembly
-- The registry's theorems, which the checks below restate.
import StrataPython.Dyn.Sem.Modules.ModelClassesProps
-- The `#guard`s below run as compiled code, and the walk reads the environment.
meta import StrataPython.Dyn.Sem.Modules.ModelClasses
meta import StrataPython.Dyn.Sem.Modules.Names
meta import Lean

set_option autoImplicit false

/-!
# The registry of the models' classes

`ModelClassDecl.all` is what the library makes: every declaration of the environment is in it,
only the maker calls `modelClassWith`, and every class a call site makes is a registered
declaration's. Its classes are those of CPython's inventory (`classNames`), its trees are closed
(`ModelClassDecl.all_closed`), and two of its declarations and a missing name are pinned to
CPython's facts. Twins show that the closure and the inventory catch a wrong nested base and a
missing class.
-/

namespace StrataPython.Dyn.Sem.Modules.ModelClassesTest

open Lean Elab Command StrataPython.Dyn.Sem StrataPython.Dyn.Sem.Modules

/-- The text of a key: `builtins.<name>` or `<module>.<qualname>`, as CPython's inventory names it. -/
private meta def keyText : ModelClassKey → String
  | .builtin b => s!"builtins.{b.info.name}"
  | .model mod q => s!"{mod}.{q}"

/-- The registry's classes by name, sorted. -/
private meta def names (ds : List ModelClassDecl) : List String :=
  (ds.map (keyText ·.key)).mergeSort (· ≤ ·)

/-! ## What the library makes -/

/-- The walk of the constants that `inScope` admits: each constant of type `ModelClassDecl` is in
the registry, only the maker calls `modelClassWith`, and every class a definition makes is a
registered declaration's, `d.make` of a registered constant `d`: any other use of
`ModelClassDecl.make`, and any use of `ModelClassRef.make` or `ModelClassRef.makeAll`, fails.
The counts of declarations and of call sites. -/
private meta def walk (inScope : Name → Bool) : CommandElabM (Nat × Nat) := do
  let env ← getEnv
  let some allInfo := env.find? ``ModelClassDecl.all | throwError "no registry"
  let registered := allInfo.value!.getUsedConstants
  let mut decls := 0
  let mut sites := 0
  for (n, ci) in env.constants.toList do
    unless inScope n do continue
    if ci.type.isConstOf ``ModelClassDecl then
      decls := decls + 1
      unless registered.contains n do throwError m!"{privateToUserName n} is not in ModelClassDecl.all"
    let some v := ci.value? (allowOpaque := true) | continue
    let used := v.getUsedConstants
    -- The maker, and the definitions the compiler makes from it.
    let maker := (``ModelClassRef.make).isPrefixOf n || (``ModelClassRef.makeAll).isPrefixOf n
    if used.contains ``modelClassWith && !maker then
      throwError m!"{privateToUserName n} calls modelClassWith, not through a declaration"
    if maker || n == ``ModelClassDecl.make then continue
    let bad ← IO.mkRef false
    let count ← IO.mkRef 0
    v.forEach' fun e => do
      if let .const f _ := e.getAppFn then
        if f == ``ModelClassDecl.make then
          -- A registered declaration's class: counted, and its partial applications not visited.
          if e.getAppNumArgs == 5 && e.getAppArgs[4]!.constName?.any registered.contains then
            count.modify (· + 1)
            return false
          bad.set true
        if f == ``ModelClassRef.make || f == ``ModelClassRef.makeAll then bad.set true
      return true
    if ← bad.get then throwError m!"{privateToUserName n} makes a class not from a registered declaration"
    sites := sites + (← count.get)
  return (decls, sites)

/-- Whether `n` is one of the twins below, which the walk of the library leaves out. -/
private meta def isTwin (n : Name) : Bool :=
  (`StrataPython.Dyn.Sem.Modules.ModelClassesTest.Twins).isPrefixOf (privateToUserName n)

/-- info: 24 declarations, all in the registry; modelClassWith called by the maker only; 42 classes made at call sites, each from a registered declaration -/
#guard_msgs in
run_cmd do
  let (decls, sites) ← walk (!isTwin ·)
  logInfo m!"{decls} declarations, all in the registry; modelClassWith called by the maker only; \
    {sites} classes made at call sites, each from a registered declaration"

/-! ### Twins: each way around the registry fails the walk -/

namespace Twins

section
variable {m : Type → Type 1} {V : Type} [PyWrites m V] [PyNew m V]

/-- A declaration left out of the registry. -/
def extraDecl : ModelClassDecl := { spec := finalSpec, bases := [.builtin .tuple] }

/-- A class made without a declaration. -/
def bypass : m V :=
  modelClassWith finalSpec (PyPure.imm (m := m) (.builtin .type)) #[PyPure.imm (m := m) (.builtin .tuple)]

/-- A class made from an inline declaration. -/
def inlineDecl : m V := ({ spec := finalSpec, bases := [.builtin .tuple] } : ModelClassDecl).make

/-- A class made from an inline reference. -/
def viaRef : m V := ModelClassRef.make (.model finalSpec (.builtin .type) [.builtin .tuple])

/-- Classes made from whatever declarations a caller passes. -/
def viaPartial (ds : List ModelClassDecl) : m (List V) := ds.mapM ModelClassDecl.make

/-- Classes made from inline references through the list half of the maker. -/
def viaAll : m (List V) := ModelClassRef.makeAll [.model finalSpec (.builtin .type) [.builtin .tuple]]

end

end Twins

/-- error: StrataPython.Dyn.Sem.Modules.ModelClassesTest.Twins.extraDecl is not in ModelClassDecl.all -/
#guard_msgs in
run_cmd discard <| walk (· == ``Twins.extraDecl)

/-- error: StrataPython.Dyn.Sem.Modules.ModelClassesTest.Twins.bypass calls modelClassWith, not through a declaration -/
#guard_msgs in
run_cmd discard <| walk (· == ``Twins.bypass)

/-- error: StrataPython.Dyn.Sem.Modules.ModelClassesTest.Twins.inlineDecl makes a class not from a registered declaration -/
#guard_msgs in
run_cmd discard <| walk (· == ``Twins.inlineDecl)

/-- error: StrataPython.Dyn.Sem.Modules.ModelClassesTest.Twins.viaRef makes a class not from a registered declaration -/
#guard_msgs in
run_cmd discard <| walk (· == ``Twins.viaRef)

/-- error: StrataPython.Dyn.Sem.Modules.ModelClassesTest.Twins.viaPartial makes a class not from a registered declaration -/
#guard_msgs in
run_cmd discard <| walk (· == ``Twins.viaPartial)

/-- error: StrataPython.Dyn.Sem.Modules.ModelClassesTest.Twins.viaAll makes a class not from a registered declaration -/
#guard_msgs in
run_cmd discard <| walk (· == ``Twins.viaAll)

/-! ## The registry against CPython -/

-- The registry's classes are those of CPython's inventory of the classes the models reach.
#guard names ModelClassDecl.all.toList == (classNames.map (·.1)).mergeSort (· ≤ ·)

-- Closed and ordered, as the theorems state.
#guard ModelClassDecl.closedIn ModelClassDecl.all.toList
#guard ModelClassDecl.orderedIn [] ModelClassDecl.all.toList

-- `typing.Any`: of the metaclass `typing._AnyMeta`, with the base `object`.
#guard (ModelClassDecl.find? "typing" "Any").map (·.ref.shape) ==
  some (.model "typing" "Any", [.model "typing" "_AnyMeta", .builtin .object])
-- `dataclasses.FrozenInstanceError`: of `type`, with the base `AttributeError`.
#guard (ModelClassDecl.find? "dataclasses" "FrozenInstanceError").map (·.ref.shape) ==
  some (.model "dataclasses" "FrozenInstanceError", [.builtin .type, .builtin .AttributeError])
-- `_tuplegetter` is a class of `collections`, not of `typing`.
#guard (ModelClassDecl.find? "typing" "_tuplegetter").isNone
#guard (ModelClassDecl.find? "collections" "_tuplegetter").isSome
-- A builtin is its own key, with no metaclass or bases of its own.
#guard (ModelClassRef.builtin .type).shape == (.builtin .type, [])

/-! ## Twins: what the checks catch -/

/-- `typing._Final` built on `tuple`, a copy that `_SpecialGenericAlias`'s tree would make first. -/
private meta def wrongFinal : ModelClassDecl := { finalDecl with bases := [.builtin .tuple] }

/-- The registry with `_SpecialGenericAlias` built on a `_BaseGenericAlias` over `wrongFinal`: its
immediate bases keep their names. -/
private meta def wrongTree : List ModelClassDecl := ModelClassDecl.all.toList.map fun d =>
  if d.key == specialGenericAliasDecl.key then
    { d with bases := [notIterableDecl, ({ baseGenericAliasDecl with bases := [wrongFinal] } : ModelClassDecl)] }
  else d

-- The closure walks the whole tree, so the wrong nested base fails it.
#guard !ModelClassDecl.closedIn wrongTree

/-- The registry with `Field` renamed: still closed, since no class is built on it. -/
private meta def missingField : List ModelClassDecl := ModelClassDecl.all.toList.map fun d =>
  if d.key == fieldDecl.key then { d with spec := { d.spec with name := "Other", qualname := "Other" } }
  else d

-- The inventory catches the missing class.
#guard ModelClassDecl.closedIn missingField
#guard names missingField != (classNames.map (·.1)).mergeSort (· ≤ ·)

end StrataPython.Dyn.Sem.Modules.ModelClassesTest
