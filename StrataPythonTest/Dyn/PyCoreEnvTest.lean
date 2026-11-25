/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
-- The `#guard`s below run as compiled code.
meta import StrataPythonTest.Dyn.PyCoreEnvCheck

set_option autoImplicit false

/-!
# The typed Python environment's rows

The rows and the partial operations agree with the declarations and with each other
(`PyCoreEnv.Rows.problems`, `StrataPythonTest/Dyn/PyCoreEnvCheck.lean`), and the check finds each problem it names
on a wrong row or table, compared as data.  A domain that is no test because it changes the
state has none: no plain `Bool` operation without successors of `PyCoreEnv`, `Py` or `Base`
writes or calls, so the test's domain returns another type.  `StrataPythonTestExtra/PyCoreEnvFilesTest.lean` checks
the ledger and the typed-module check on their files.
-/

namespace StrataPython.Dyn.PyCoreEnvTest

open Strata.Dyn
open StrataPython.Dyn.PyCoreEnv
open StrataPython.Dyn.PyCoreEnv.Rows (Problem FormProblem)

#guard Rows.problems.isEmpty

-- The index is closed: every operation has a row, found by its name.
#guard Operation.all.all fun o => Operation.ofName? o.row.name == some o
#guard Operation.ofName? Py.add.name == none

/-! ## Partial operations -/

/-- `intMod`'s partial operation, changed by `f`. -/
private meta def modRow (f : Partial → Partial) : Partial :=
  f { total := ⟨intModTotal.ref⟩, domain := ⟨intModDefined.ref⟩, raises := "ZeroDivisionError",
      arg := .message "integer modulo by zero" }

/-- The problem of `p` as the partial operation of `raising`, if any. -/
private meta def partialProblem (raising : TOp) (p : Partial) : Option Problem :=
  match p.check raising with
  | .ok () => none
  | .error e => some e

#guard partialProblem ⟨intMod.ref⟩ (modRow id) == none
-- `intEq` is no total form of `intMod`: it returns a `Bool`.
#guard partialProblem ⟨intMod.ref⟩ (modRow ({ · with total := ⟨intEq.ref⟩ })) ==
  some (.resultDiffers intEq.name intMod.name)
-- Nor is `listIndexValid` its domain: it takes a list.
#guard partialProblem ⟨intMod.ref⟩ (modRow ({ · with domain := ⟨listIndexValid.ref⟩ })) ==
  some (.operandsDiffer intMod.name)
-- A raising form without an error successor.
#guard partialProblem ⟨intModTotal.ref⟩ (modRow id) == some (.raisingSuccessors intModTotal.name)
-- An exception's argument that is an operand that is not a `String`: `listGet`'s index.
#guard partialProblem ⟨listGet.ref⟩
    { total := ⟨listGetTotal.ref⟩, domain := ⟨listIndexValid.ref⟩, raises := "IndexError",
      arg := .operand 1 } ==
  some (.argNotString listGet.name)
-- A change before the exception that is not on the operands: `listAppend` takes a value.
#guard partialProblem ⟨iterNext.ref⟩
    { total := ⟨iterNextTotal.ref⟩, domain := ⟨iterHasNext.ref⟩, onError := some ⟨listAppend.ref⟩,
      raises := "StopIteration", arg := .none } ==
  some (.changeShape listAppend.name iterNext.name)
-- A form with a variadic operand, and a total form with an error successor.
#guard partialProblem ⟨intMod.ref⟩ (modRow ({ · with total := ⟨listNew.ref⟩ })) == some (.notPlain listNew.name)
#guard partialProblem ⟨intMod.ref⟩ (modRow ({ · with total := ⟨intMod.ref⟩ })) ==
  some (.formSuccessors intMod.name intModDefined.name)
-- A domain that is not a test.
#guard partialProblem ⟨intMod.ref⟩ (modRow ({ · with domain := ⟨intModTotal.ref⟩ })) ==
  some (.domainNotTest intModTotal.name)
-- A raising form that calls, whose total form is pure: `py.add` raising, `py.isNot` total.
#guard partialProblem ⟨Py.add.ref⟩
    { total := ⟨Py.isNot.ref⟩, domain := ⟨Py.isDefined.ref⟩, raises := "TypeError", arg := .none } ==
  some (.raisingEffect Py.add.name)
-- A class no `except` of a typed module matches.
#guard partialProblem ⟨intMod.ref⟩ (modRow ({ · with raises := "NotAnException" })) ==
  some (.unmatchedRaise intMod.name "NotAnException")

/-! ## The rows against the declarations -/

/-- `rows` with the row of `n` changed by `f`. -/
private meta def withRow (n : Name) (f : Row → Row) : Array Row :=
  rows.map fun r => if r.name == n then f r else r

-- A raising form's partial operation that is wrong is reported, here with its total form, which
-- a typed form applies.
#guard Rows.declProblemsOf (withRow intMod.name ({ · with raising := some (modRow ({ · with total := ⟨intEq.ref⟩ })) })) ==
  #[.resultDiffers intEq.name intMod.name, .totalTyped intEq.name]

-- A partial operation that names a form without a row.
#guard Rows.declProblemsOf (rows.filter (·.name != intModTotal.name)) ==
  #[.noRow intModTotal.name, .formWithoutRow intMod.name intModTotal.name]

-- An operation without a row, and one with two.
#guard Rows.declProblemsOf (rows.filter (·.name != intAdd.name)) == #[.noRow intAdd.name]
#guard Rows.declProblemsOf (rows ++ rows.extract 0 1) == #[.rows Py.intLit.name 2]

-- A typed operation with an error successor that is no raising form, and a total form that a
-- typed form applies.
#guard Rows.declProblemsOf (withRow intMod.name ({ · with raising := none })) == #[.unlistedRaising intMod.name]
#guard Rows.declProblemsOf
    (withRow intModTotal.name ({ · with role := .typed [{ src := .op ⟨Py.mod.ref⟩ }] })) ==
  #[.totalTyped intModTotal.name]

-- A row whose form bounds an operand's classes, a premise, means a named approximation.
#guard Rows.declProblemsOf (withRow strEqual.name ({ · with meaning := .exact })) ==
  #[.boundNotApprox strEqual.name]

-- A class a representation holds that `pyc.typeIs` does not name.
#guard Rows.declProblemsOf rows (typeIsClasses.erase "dict") == #[.unnamedClass .dict "dict"]

-- Class operands that are not strings: `pyc.typeIs`'s first is the value it tests.  From its
-- third operand on, all are its variadic strings.
#guard Rows.declProblemsOf
    (withRow typeIs.name ({ · with classArgs := some { first := 0, rest := true, classes := .any } })) ==
  #[.classArgs typeIs.name]
#guard Rows.declProblemsOf
    (withRow typeIs.name ({ · with classArgs := some { first := 2, rest := true, classes := .any } })) == #[]

/-! ## Forms and coercions: one wrong table per problem -/

/-- The problems of a table of the rows' injections and downcasts, so that a fact makes a value
of each representation that has a downcast, and one typed form per row. -/
private meta def formProblems (forms : List (TOp × Form)) : Array Problem :=
  Rows.formProblemsOf <| rows.filter (·.role matches .inject | .downcast) ++
    forms.toArray.map fun (op, f) => { op, role := .typed [f], meaning := .exact }

/-- The problem `why` of the form `f` applying `op`. -/
private meta def formProblem (op : TOp) (f : Form) (why : FormProblem) : Problem :=
  .form op.ref.name f.src why

private meta def call : Source := .method "m" "f"

-- A form that does not account for its source's operands, by the signature or by itself, or
-- guards one its source does not have.
#guard let f := { src := .op ⟨Py.add.ref⟩, args := some #[.operand 0, .lit "int"] }
  formProblems [(⟨typeIs.ref⟩, f)] == #[formProblem ⟨typeIs.ref⟩ f (.arity (.exactly 2) (.exactly 1))]
#guard let f := { src := .op ⟨Py.noneLit.ref⟩, args := some #[.lit "ValueError", .operand 0] }
  formProblems [(⟨newError.ref⟩, f)] == #[formProblem ⟨newError.ref⟩ f (.arity (.exactly 0) (.exactly 1))]
-- A variadic operation may take all of a fixed source's operands.
#guard formProblems [(⟨listNew.ref⟩, { src := .op ⟨Py.add.ref⟩ })] == #[]
#guard let f := { src := .raised "ValueError", args := some #[.lit "ValueError", .operand 1] }
  formProblems [(⟨newError.ref⟩, f)] == #[formProblem ⟨newError.ref⟩ f (.dropped 0)]
#guard let f := { src := call, args := some #[.operand 0] }
  formProblems [(⟨intAdd.ref⟩, f)] == #[formProblem ⟨intAdd.ref⟩ f .notParams]
#guard let f := { src := call, args := some #[.operand 0, .operand 0] }
  formProblems [(⟨intAdd.ref⟩, f)] == #[formProblem ⟨intAdd.ref⟩ f .takenTwice]
#guard let f := { src := .op ⟨Py.mod.ref⟩, guards := #[(2, .none)] }
  formProblems [(⟨intMod.ref⟩, f)] == #[formProblem ⟨intMod.ref⟩ f (.guardRange 2)]
-- A variadic source may have the operand a guard names; but a nullary operation that takes all
-- of its source's operands applies to none, so it has no guarded operand.
#guard formProblems [(⟨listNew.ref⟩, { src := .op ⟨Py.mkList.ref⟩, guards := #[(0, .none)] })] == #[]
#guard let f := { src := .op ⟨Py.mkList.ref⟩, guards := #[(0, .none)] }
  formProblems [(⟨dictNew.ref⟩, f)] == #[formProblem ⟨dictNew.ref⟩ f (.guardRange 0)]

-- Constants and adapters that do not fit the operation.
#guard let f := { src := call, args := some #[.operand 0, .lit "1"] }
  formProblems [(⟨intAdd.ref⟩, f)] == #[formProblem ⟨intAdd.ref⟩ f (.constant (some .int))]
#guard let f := { src := call, result := .none }
  formProblems [(⟨intAdd.ref⟩, f)] == #[formProblem ⟨intAdd.ref⟩ f .noneOfValue]
#guard let f := { src := call, result := .negated "s" }
  formProblems [(⟨intAdd.ref⟩, f)] == #[formProblem ⟨intAdd.ref⟩ f .negatesNonBool]
#guard let f := { src := call }
  formProblems [(⟨listAppend.ref⟩, f)] == #[formProblem ⟨listAppend.ref⟩ f .notValue]
-- A store's form keeps the store's `Unit`: an operation with a value in its place is wrong, though
-- it takes the same operands.
#guard formProblems [(⟨dictSet.ref⟩, { src := .op ⟨Py.setItem.ref⟩ })] == #[]
#guard let f := { src := .op ⟨Py.setItem.ref⟩ }
  formProblems [(⟨dictGetOr.ref⟩, f)] == #[formProblem ⟨dictGetOr.ref⟩ f .notUnit]
-- `None` where a parameter is no value.
#guard let f := { src := call, args := some #[.operand 0, .none] }
  formProblems [(⟨dictHas.ref⟩, f)] == #[formProblem ⟨dictHas.ref⟩ f (.noneConstant (some .str))]
-- A bound on the classes of an operand the form takes in a representation, or of one it does not
-- take, which it then does not account for either.
#guard let f := { src := call, within := #[(1, ["str"])] }
  formProblems [(⟨strEqual.ref⟩, f)] == #[formProblem ⟨strEqual.ref⟩ f (.boundNotAny 1)]
#guard let f := { src := call, args := some #[.operand 0, .operand 1], within := #[(2, ["str"])] }
  formProblems [(⟨strEqual.ref⟩, f)] ==
    #[formProblem ⟨strEqual.ref⟩ f (.dropped 2), formProblem ⟨strEqual.ref⟩ f (.boundNotAny 2)]
-- A variadic form may bound its first operand: `[None]` gives it one.
#guard formProblems [(⟨listNew.ref⟩, { src := .op ⟨Py.mkList.ref⟩, within := #[(0, ["NoneType"])] })] == #[]

-- Two forms one operand list fits: of two operations on one representation; over an iterator,
-- which no fact makes, so any value fits; of one operation, but applying it to other values
-- (`None is None`).  Two forms on different representations fit no one operand list.
#guard formProblems [(⟨intAdd.ref⟩, { src := call }), (⟨intLt.ref⟩, { src := call })] ==
  #[.overlap intAdd.name intLt.name call]
#guard formProblems [(⟨intAdd.ref⟩, { src := call }), (⟨strConcat.ref⟩, { src := call })] == #[]
-- An empty list display, and one whose first element is `None`, fit no one operand list.
#guard let empty := { src := .op ⟨Py.mkList.ref⟩, args := some #[] }
  let firstNone := { src := .op ⟨Py.mkList.ref⟩, guards := #[(0, .none)] }
  formProblems [(⟨listNew.ref⟩, empty), (⟨listNew.ref⟩, firstNone)] == #[] &&
    formProblems [(⟨listNew.ref⟩, firstNone), (⟨listNew.ref⟩, empty)] == #[]
#guard formProblems [(⟨iterNext.ref⟩, { src := .op ⟨Py.next.ref⟩ }),
    (⟨iterHasNext.ref⟩, { src := .op ⟨Py.next.ref⟩ })] ==
  #[.overlap iterNext.name iterHasNext.name (.op ⟨Py.next.ref⟩)]
-- A bound on an operand's classes excludes a value a representation holds, so `strEqual` and
-- `strEq` fit no one operand list; it meets `None` where it admits `NoneType`.
#guard formProblems [(⟨strEq.ref⟩, { src := call }),
    (⟨strEqual.ref⟩, { src := call, within := #[(0, ["NoneType", "str"])] })] == #[]
#guard formProblems [(⟨strEqual.ref⟩, { src := call, within := #[(0, ["NoneType"])] }),
    (⟨strEq.ref⟩, { src := call, args := some #[.operand 1, .lit "None"], guards := #[(0, .none)] })] ==
  #[.overlap strEqual.name strEq.name call]
-- A string literal meets a bound admitting `str`: the guard reads the instruction, the bound the
-- database, whose view of `py.strLit("ACTIVE")` may be `NoneType | str`.
#guard formProblems [(⟨strEqual.ref⟩, { src := .op ⟨Py.eq.ref⟩, within := #[(0, ["NoneType", "str"])] }),
    (⟨strEq.ref⟩,
      { src := .op ⟨Py.eq.ref⟩, args := some #[.lit "ACTIVE", .operand 1], guards := #[(0, .str "ACTIVE")] })] ==
  #[.overlap strEqual.name strEq.name (.op ⟨Py.eq.ref⟩)]
-- `get(d, k, v)` and `get(d, k, None)` with `v` guarded to be `None` apply one operation to the
-- same values; with `v` guarded to be another literal, they do not.
#guard let src := Source.method "dict" "get"
  let guarded (l : Lit) : Form := { src, args := some #[.operand 0, .operand 1, .none], guards := #[(2, l)] }
  formProblems [(⟨dictGetOr.ref⟩, { src }), (⟨dictGetOr.ref⟩, guarded .none)] == #[] &&
    formProblems [(⟨dictGetOr.ref⟩, { src }), (⟨dictGetOr.ref⟩, guarded (.str "x"))] ==
      #[.overlap dictGetOr.name dictGetOr.name src]
#guard formProblems
    [(⟨typeIs.ref⟩, { src := .op ⟨Py.is_.ref⟩, args := some #[.operand 1, .lit "NoneType"], guards := #[(0, .none)] }),
     (⟨typeIs.ref⟩, { src := .op ⟨Py.is_.ref⟩, args := some #[.operand 0, .lit "int"], guards := #[(1, .none)] })] ==
  #[.overlap typeIs.name typeIs.name (.op ⟨Py.is_.ref⟩)]

-- Coercions of the wrong shape: a downcast from a list, and one that runs user code and raises
-- (`py.truthy`), an injection from any value.
#guard Rows.formProblemsOf #[{ op := ⟨listIter.ref⟩, role := .downcast, meaning := .exact }] ==
  #[.downcastShape listIter.name]
#guard Rows.formProblemsOf #[{ op := ⟨Py.truthy.ref⟩, role := .downcast, meaning := .exact }] ==
  #[.downcastShape Py.truthy.name]
#guard Rows.formProblemsOf #[{ op := ⟨asInt.ref⟩, role := .inject, meaning := .exact }] ==
  #[.injectShape asInt.name]

-- Two injections of one representation, and two downcasts into one.
#guard Rows.formProblemsOf (#[0, 1].map fun _ => { op := ⟨Py.intLit.ref⟩, role := .inject, meaning := .exact }) ==
  #[.twoInjections .int]
#guard Rows.formProblemsOf (#[0, 1].map fun _ => { op := ⟨asStr.ref⟩, role := .downcast, meaning := .exact }) ==
  #[.twoDowncasts .str]

/-! ## How a problem reads -/

/-- info: "pyc.intAdd of m.f: a string constant where its parameter is StrataPython.Dyn.PyCoreEnv.Rep.int" -/
#guard_msgs in
#eval (formProblem ⟨intAdd.ref⟩ { src := call } (.constant (some .int))).text
/-- info: "pyc.dictGetOr of m.f: None where its parameter is StrataPython.Dyn.PyCoreEnv.Rep.str" -/
#guard_msgs in
#eval (formProblem ⟨dictGetOr.ref⟩ { src := call } (.noneConstant (some .str))).text
/-- info: "pyc.strEqual of m.f: bounds the classes of operand 1, which it does not take as any value" -/
#guard_msgs in
#eval (formProblem ⟨strEqual.ref⟩ { src := call } (.boundNotAny 1)).text
/-- info: "pyc.intModTotal: its successors are not one err receiving a py.Value" -/
#guard_msgs in
#eval (Problem.raisingSuccessors intModTotal.name).text

end StrataPython.Dyn.PyCoreEnvTest
