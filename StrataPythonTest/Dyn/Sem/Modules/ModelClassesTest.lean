/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

-- Assembly supplies every model module and the public twin of the maker below.
public import StrataPython.Dyn.Sem.Assembly
-- The run's start, which makes the classes of a run's model modules.
import StrataPython.Dyn.Sem.ModelStart
-- The registry's theorems, which the checks below restate.
import StrataPython.Dyn.Sem.Modules.ModelClassesProps
import StrataPythonTest.Dyn.Sem.Modules.ModelClassesMissingBodyFixture
-- The prefix twin below is public, as the start is; its type names the maker's reference.
public import StrataPython.Dyn.Sem.Modules.ModelClasses
-- The `#guard`s below run as compiled code, and the walk reads the environment.
meta import StrataPython.Dyn.Sem.Modules.ModelClasses
meta import StrataPython.Dyn.Sem.Modules.Names
meta import Lean

set_option autoImplicit false

/-!
# The registry of the models' classes

The audit reads the library's implementation bodies, private ones included. It checks that the
registry lists every model class declaration, that only the reader, the writer and the run's
start's two checks of a kept class use the reserved key helper, and that only the maker and its
compiler auxiliaries call `modelClassWith`.
The literal key form `<the model's class ...>` is reserved to the writer; the audit does not
catch keys computed at run time. Every call to the declaration maker must name a registered
declaration, but the classes of a run's model modules, which only the run's start makes from the
checked set (`startClasses`).

The registry's names match CPython's inventory (`classNames`), its trees are closed
(`ModelClassDecl.all_closed`), and two declarations and a missing name are pinned to CPython's
facts. Twins also check that the audit rejects bypasses and unavailable bodies.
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

/-- The two mutual makers and their exact compiler auxiliaries. A nested declaration is not
part of the maker merely because its name starts the same way. -/
private meta def refMakerNames : List Name :=
  [``ModelClassRef.make, ``ModelClassRef.makeAll].flatMap fun n =>
    [n, .str n "_f", .str n "_sunfold", Compiler.mkUnsafeRecName n]

/-- A complete reserved key spelled literally anywhere in a body. Checking the body rather than
just an argument of `moduleAdd` catches aliases and other table-writing operations. -/
private meta def hasReservedKeyLiteral (body : Expr) : Bool :=
  (body.find? fun e => match e with
    | .lit (.strVal s) => s.startsWith "<the model's class " && s.endsWith ">"
    | _ => false).isSome

/-- Audit the selected definitions for reserved keys and maker references, and count registered
class declarations, call sites and the start's uses of the maker. The run's start, the one
declaration `startClasses` by its exact name, makes the classes of the checked set, and reads their
keys only in its two checks of a kept class (`keptClass?`, `classAt`). An implementation selected
by `mustRead` may not be opaque to the walk. -/
private meta def walkIn (env : Environment) (inScope mustRead : Name → Bool) :
    CommandElabM (Nat × Nat × Nat) := do
  let some allBody := (env.find? ``ModelClassDecl.all).bind (·.value?) |
    throwError "the registry has no body to audit"
  let some common := env.getModuleIdx? `StrataPython.Dyn.Sem.Modules.Common |
    throwError "the model class maker's module is not imported"
  let registered := allBody.getUsedConstants
  let mut decls := 0
  let mut sites := 0
  let mut starts := 0
  for (n, ci) in env.constants.toList do
    unless inScope n do continue
    match ci with
    | .thmInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ => continue
    | _ => pure ()
    if ci.type.isConstOf ``ModelClassDecl then
      decls := decls + 1
      unless registered.contains n do throwError m!"{privateToUserName n} is not in ModelClassDecl.all"
    let some v := ci.value? (allowOpaque := true) | do
      if mustRead n then throwError m!"{privateToUserName n} has no body to audit"
      continue
    let used := v.getUsedConstants
    let fromCommon := env.getModuleIdxFor? n == some common
    let writer := fromCommon && n == ``modelClassWith
    let keyOwner := writer || (fromCommon && n == ``modelClass?) || n == ``keptClass? ||
      n == ``classAt
    if used.contains ``modelClassModule && !keyOwner then
      throwError m!"{privateToUserName n} uses the reserved model class key"
    if !writer && hasReservedKeyLiteral v then
      throwError m!"{privateToUserName n} uses a literal of reserved form <the model's class ...>"
    let maker := fromCommon && refMakerNames.contains n
    if used.contains ``modelClassWith && !maker then
      throwError m!"{privateToUserName n} calls modelClassWith, not through a declaration"
    if maker || (fromCommon && n == ``ModelClassDecl.make) then continue
    -- The run's start: the classes of the checked set, which no registered declaration names. Only
    -- the start's declaration itself, not a declaration in its namespace.
    if n == ``startClasses then
      if used.contains ``ModelClassRef.makeAll then starts := starts + 1
      continue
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
        if refMakerNames.contains f then bad.set true
      return true
    if ← bad.get then throwError m!"{privateToUserName n} makes a class not from a registered declaration"
    sites := sites + (← count.get)
  return (decls, sites, starts)

/-- Audit a twin in the ordinary test environment, requiring every selected body. -/
private meta def walk (inScope : Name → Bool) : CommandElabM (Nat × Nat × Nat) := do
  walkIn (← getEnv) inScope inScope

/-- info: 24 declarations, all in the registry; modelClassWith called by the maker only; 42 classes made at call sites, each from a registered declaration; the run's classes made by the start only (1) -/
#guard_msgs in
run_cmd do
  -- The ordinary imports hide some bodies and omit private declarations altogether.
  let env ← liftM (m := IO) <| importModules #[
    { module := `StrataPython.Dyn.Sem.Assembly },
    { module := `StrataPython.Dyn.Sem.ModelStart },
    { module := `StrataPython.Dyn.Sem.Modules.ModelClasses }] {} (level := .private)
  let inLibrary (n : Name) : Bool :=
    let mod := env.getModuleIdxFor? n >>= (env.header.moduleNames[·.toNat]?)
    mod.any (`StrataPython.Dyn.Sem).isPrefixOf
  let (decls, sites, starts) ← walkIn env (fun _ => true) inLibrary
  logInfo m!"{decls} declarations, all in the registry; modelClassWith called by the maker only; \
    {sites} classes made at call sites, each from a registered declaration; the run's classes made \
    by the start only ({starts})"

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

/-- Replace the cache entry for a model's class without calling its maker. -/
def manualIntern : m V := do
  let key := modelClassModule finalSpec.module finalSpec.qualname
  let mod ← PyPure.allocObj (PyPure.imm (m := m) (.builtin .module))
    (.module key #[] true #[("class", PyPure.imm (m := m) (.builtin .tuple))])
  PyReads.moduleAdd key mod
  finalDecl.make

/-- The same write as `manualIntern`, with the reserved key spelled as a literal. -/
def literalIntern : m V := do
  let key := "<the model's class typing._Final>"
  let mod ← PyPure.allocObj (PyPure.imm (m := m) (.builtin .module))
    (.module key #[] true #[("class", PyPure.imm (m := m) (.builtin .tuple))])
  PyReads.moduleAdd key mod
  finalDecl.make

/-- A direct call named under the maker, but not part of its implementation. -/
@[expose] public def _root_.StrataPython.Dyn.Sem.Modules.ModelClassRef.make.adhoc : m V :=
  modelClassWith finalSpec (PyPure.imm (m := m) (.builtin .type)) #[PyPure.imm (m := m) (.builtin .tuple)]

end

open Strata.Dyn Strata.Dyn.Exec in
/-- The start's making of the classes of a run (`startClasses`), outside the start. -/
def offStart (refs : List ModelClassRef) : Except String (Except Value (List Value) × World Run) :=
  letI : Decode Run := ⟨PySem.interp Run⟩
  runAtStart (ModelClassRef.makeAll (m := PyM Run .writes true) refs) w0

end Twins

section
variable {m : Type → Type 1} {V : Type} [PyWrites m V] [PyNew m V]

/-- A maker in the namespace of the start's declaration (`startClasses`), not in it, in the
caller's world. -/
@[expose] public def _root_.StrataPython.Dyn.Sem.startClasses.sideMaker
    (r : ModelClassRef) : m V :=
  r.make

end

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

/-- error: StrataPython.Dyn.Sem.Modules.ModelClassesTest.Twins.manualIntern uses the reserved model class key -/
#guard_msgs in
run_cmd discard <| walk (· == ``Twins.manualIntern)

/-- error: StrataPython.Dyn.Sem.Modules.ModelClassesTest.Twins.literalIntern uses a literal of reserved form <the model's class ...> -/
#guard_msgs in
run_cmd discard <| walk (· == ``Twins.literalIntern)

/-- error: StrataPython.Dyn.Sem.Modules.ModelClassRef.make.adhoc calls modelClassWith, not through a declaration -/
#guard_msgs in
run_cmd discard <| walk (· == ``ModelClassRef.make.adhoc)

/-- error: StrataPython.Dyn.Sem.Modules.ModelClassesMissingBodyFixture.hidden has no body to audit -/
#guard_msgs in
run_cmd discard <| walk (· == ``ModelClassesMissingBodyFixture.hidden)

/-- error: StrataPython.Dyn.Sem.Modules.ModelClassesTest.Twins.offStart makes a class not from a registered declaration -/
#guard_msgs in
run_cmd discard <| walk (· == ``Twins.offStart)

/-- error: StrataPython.Dyn.Sem.startClasses.sideMaker makes a class not from a registered declaration -/
#guard_msgs in
run_cmd discard <| walk (· == ``startClasses.sideMaker)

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
-- The C types, each of which is its own solid base, as in CPython (`s506_meta_mro_ctype_layout`
-- checks the layout error for each one).
#guard names (ModelClassDecl.all.toList.filter (·.spec.cType)) ==
  ["collections._tuplegetter", "types.GenericAlias", "types.UnionType"]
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
