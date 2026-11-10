/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Every focused Lean suite as one Lake target: `lake exe admissionPyLateV0Tests`.
-/
import StrataPython.Admission.PyLateV0.Tests.Emptiness
import StrataPython.Admission.PyLateV0.Tests.Calls
import StrataPython.Admission.PyLateV0.Tests.Compatibility
import StrataPython.Admission.PyLateV0.Tests.ContractPrelude
import StrataPython.Admission.PyLateV0.Tests.Contracts
import StrataPython.Admission.PyLateV0.Tests.EmptinessRules
import StrataPython.Admission.PyLateV0.Tests.Expressions
import StrataPython.Admission.PyLateV0.Tests.Fixpoint
import StrataPython.Admission.PyLateV0.Tests.KnownMethods
import StrataPython.Admission.PyLateV0.Tests.Plan
import StrataPython.Admission.PyLateV0.Tests.Protocols
import StrataPython.Admission.PyLateV0.Tests.Statements
import StrataPython.Admission.PyLateV0.Tests.TypedDictPolicy
import StrataPython.Admission.PyLateV0.Tests.SyntaxPlans
import StrataPython.Admission.PyLateV0.Tests.Validate
import StrataPython.Admission.PyLateV0.Tests.StructuralExpressions
import StrataPython.Admission.PyLateV0.Tests.ShapePolicy

def main : IO Unit := do
  StrataPython.Admission.PyLateV0.Tests.Emptiness.runAll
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
