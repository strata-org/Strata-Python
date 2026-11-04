/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Every focused Lean suite as one Lake target: `lake exe admissionPyLateV0Tests`.
-/
module

public import StrataPython.Admission.PyLateV0.Tests.Annotations
public import StrataPython.Admission.PyLateV0.Tests.Emptiness
public import StrataPython.Admission.PyLateV0.Tests.Calls
public import StrataPython.Admission.PyLateV0.Tests.Compatibility
public import StrataPython.Admission.PyLateV0.Tests.ContractPrelude
public import StrataPython.Admission.PyLateV0.Tests.Contracts
public import StrataPython.Admission.PyLateV0.Tests.EmptinessRules
public import StrataPython.Admission.PyLateV0.Tests.Expressions
public import StrataPython.Admission.PyLateV0.Tests.Fixpoint
public import StrataPython.Admission.PyLateV0.Tests.KnownMethods
public import StrataPython.Admission.PyLateV0.Tests.Plan
public import StrataPython.Admission.PyLateV0.Tests.Protocols
public import StrataPython.Admission.PyLateV0.Tests.Statements
public import StrataPython.Admission.PyLateV0.Tests.TypedDictPolicy
public import StrataPython.Admission.PyLateV0.Tests.SyntaxPlans
public import StrataPython.Admission.PyLateV0.Tests.Validate
public import StrataPython.Admission.PyLateV0.Tests.StructuralExpressions
public import StrataPython.Admission.PyLateV0.Tests.ShapePolicy
public import StrataPython.Admission.PyLateV0.Tests.Bookkeeping
public import StrataPython.Admission.PyLateV0.Tests.Cells
public import StrataPython.Admission.PyLateV0.Tests.Growth

@[expose] public section

def main : IO Unit := do
  StrataPython.Admission.PyLateV0.Tests.Emptiness.runAll
  StrataPython.Admission.PyLateV0.Tests.Cells.runAll
  StrataPython.Admission.PyLateV0.Tests.Calls.runAll
  StrataPython.Admission.PyLateV0.Tests.Compatibility.runAll
  StrataPython.Admission.PyLateV0.Tests.ContractPrelude.runAll
  StrataPython.Admission.PyLateV0.Tests.Contracts.runAll
  StrataPython.Admission.PyLateV0.Tests.ShapePolicy.runAll
  StrataPython.Admission.PyLateV0.Tests.EmptinessRules.runAll
  StrataPython.Admission.PyLateV0.Tests.Expressions.runAll
  StrataPython.Admission.PyLateV0.Tests.Fixpoint.runAll
  StrataPython.Admission.PyLateV0.Tests.KnownMethods.runAll
  StrataPython.Admission.PyLateV0.Tests.Plan.runAll
  StrataPython.Admission.PyLateV0.Tests.Protocols.runAll
  StrataPython.Admission.PyLateV0.Tests.Statements.runAll
  StrataPython.Admission.PyLateV0.Tests.TypedDictPolicy.runAll
  StrataPython.Admission.PyLateV0.Tests.SyntaxPlans.runAll
  StrataPython.Admission.PyLateV0.Tests.Validate.runAll
  StrataPython.Admission.PyLateV0.Tests.StructuralExpressions.runAll
  StrataPython.Admission.PyLateV0.Tests.Bookkeeping.runAll
  StrataPython.Admission.PyLateV0.Tests.Growth.runAll
