/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import all StrataDyn.Demote

/-! # `DemotedUnder`, spelled out

The conversion to Core takes a stage that is `DemotedUnder` the logical binders: plain control
under the binders, parameters only on entry blocks, and every reference a private cell.
`DemotedUnder` is stated through `DemotedBy`, as demotion's other shapes are; this pins that the
two are the same proposition by definition.
-/

namespace Strata.Dyn.DemotedUnderTest

variable {env : Env Unit} [base ≼ env] {α : Type}

/-- `DemotedUnder`, spelled out. -/
def spelledOut (binder : Name → Bool) (m : Module.Raw env α) : Prop :=
  PlainControlUnder binder m ∧ NoBlockParams m ∧ PrivateCells m

example (binder : Name → Bool) (m : Module.Raw env α) :
    spelledOut binder m = DemotedUnder binder m := rfl

end Strata.Dyn.DemotedUnderTest
