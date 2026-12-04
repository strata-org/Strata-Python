/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDyn.DSL
public import StrataDyn.Core.Env
public import StrataDynTest.Lower.ToyEnv
public import StrataDynTest.Lower.ToyCore
meta import StrataDynTest.Lower.ToyCore
meta import StrataDyn.Lower.Convert
meta import StrataDyn.DDMRead
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# A checked clause's assertion is kept whatever its constructors are named

A checked `ensures` asserts a tester of one constructor and returns the tester of the other, over
a datatype of two constructors.  The converted program keeps the assertion, so Core's run on the
first constructor fails the clause.  The constructors are named `x$value` and `x$fault` (Core
writes them `x'$value` and `x'$fault`), as the fold names a helper's projections; and, the twin,
`yes` and `no`.
-/

namespace Strata.Dyn.PivotSubsumesTest

open Strata.Dyn.ToyCore

/-- `toy.Value` as a datatype of the two constructors `first` and `second`. -/
public def choicePolicy (first second : String) : Core.Policy :=
  { primitives := #[(LowerTest.Toy.Value.name, .datatype {
      name := "Choice", ctors := #[{ name := first }, { name := second }] })] }

public section

#dyn_core_env CoreProjections for LowerTest.Toy (policy := choicePolicy "x$value" "x$fault")

#dyn_core_env CorePlain for LowerTest.Toy (policy := choicePolicy "yes" "no")

end

/-- `f v` checks in its `ensures` that `v` is the constructor `second`, then returns whether it is
`first`. -/
meta def source (first second : String) : String := s!"module toy \{
  func @toy.f(%v.0 : core.Choice) -> base.Bool
    ensures \{
      post.0(%r.0 : base.Bool):
        %q.0 : base.Bool = core.is{second.capitalize}(%v.0)
        %a.0 : base.Unit = core.assertFault(%q.0)
        %p.0 : base.Bool = core.is{first.capitalize}(%v.0)
        ret(%p.0)
    } \{
    entry.0(%v.0 : core.Choice):
      ret(true)
  }
}"

/-- The run of `f` on the constructor `first`, converted over `env`. -/
meta def run (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] [Core.Target env]
    (first second : String) : IO String := do
  let m ← match ← Module.read env (source first second) "choice.dyn" with
    | .ok m => pure m
    | .error e => throw (.userError s!"does not read: {e}")
  let some s := if h : DemotedUnder Core.keepsRegions m.raw then some (Lower.Stage.first m h) else none
    | throw (.userError "not demoted")
  let c ← match Lower.toCore s true with
    | .ok c => pure c
    | .error e => throw (.userError s!"refused: {e}")
  let v : Convert.Expr :=
    .op Convert.execLoc ⟨CoreTypes.constructorName (nm ["core", first]), ()⟩ none
  return match Convert.Exec.run c (nm ["toy", "f"]) [v] with
    | .ok (.assertionFailed _) => s!"f({first}): fails the ensures"
    | .ok (.returned e _) => s!"f({first}): returns {Std.format e}"
    | .ok _ => s!"f({first}): stops otherwise"
    | .error why => s!"f({first}): not run: {why}"

/--
info: f(x$value): fails the ensures
f(yes): fails the ensures
-/
#guard_msgs in
#eval show IO Unit from do
  IO.println (← run CoreProjections.env "x$value" "x$fault")
  IO.println (← run CorePlain.env "yes" "no")

end Strata.Dyn.PivotSubsumesTest
