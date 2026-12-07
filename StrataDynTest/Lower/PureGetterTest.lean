/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDyn.DSL
import StrataDynTest.Lower.ToyCore
meta import StrataDynTest.Lower.ToyCore
import all StrataDyn.Core.Policy

set_option autoImplicit false

/-!
# A function that reads the state stays a procedure

On an admitted target a state variable's read is declared `reads`, as its rule is, so the
definitions' purity filter (`unfoldableGiven`) keeps a function that reads the state a procedure,
offered as definable or not, the state variable its parameter.  A target that declares the read
pure is refused at the admission (`Core.Ref.admit`), before the conversion reads the function, so
it does not reach the check that a function reads no state itself (`Lower.stateless`).
-/

namespace Strata.Dyn.PureGetterTest

private environment PureGetter extends Core.Vocab where
  namespace core
  open base
  pure insn varGet_g : Bool
  end core

/-- `PureGetter`'s twin: the read declared `reads`. -/
private environment ReadGetter extends Core.Vocab where
  namespace core
  open base
  reads insn varGet_g : Bool
  end core

/-- `f b` returns the state variable `g`. -/
private def source := "module toy {
  func @toy.f(%b.0 : base.Bool) -> base.Bool {
    entry.0(%b.0 : base.Bool):
      %x.0 : base.Bool = core.varGet_g
      ret(%x.0)
  }
}"

/-- The Core program `source` converts to over `env`, `f` offered as definable, with the types it
uses, under the policy of one Boolean global `g`. -/
private def convert (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] : IO Unit := do
  let policy : Core.Policy :=
    { primitives := #[], globals := #[{ name := "g", type := .app Base.Bool.name #[] }] }
  let _ : Core.Target env := ⟨policy, ⟨⟩⟩
  let .ok m ← Module.read env source "toy.dyn" | throw <| .userError "module did not read"
  if h : DemotedUnder Core.keepsRegions m.raw then
    match Lower.toCore (.first m h) true (· == Name.str (.str .base "toy") "f") with
    | .ok c => IO.println (toString c.program)
    | .error e => IO.println e
  else throw <| .userError "module not demoted"

/--
info: .toy: the target is not admitted: .core.varGet_g declares another effect than its rule has
program Core;

procedure |.toy.f| (|.b#0| : bool, $dyn.state.g : bool, out result : bool)
opaque cfg |.toy.f!.entry#0| {
  |.toy.f!.entry#0|: {
    result := $dyn.state.g;
    return;
  }
};
-/
#guard_msgs in
#eval do
  convert PureGetter.env
  convert ReadGetter.env

end Strata.Dyn.PureGetterTest
