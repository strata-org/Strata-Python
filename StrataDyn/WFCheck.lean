/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.WF
import all StrataDyn.WF

set_option autoImplicit false

/-!
# What the module check returns of a well-formed module

A pass whose output is well formed by what it was given, rather than by deciding it again, computes
its result without `Module.Raw.check`, in a twin that a `csimp` equation puts in its place in
compiled code. `Module.Raw.check_of_wf` gives the equality these rewrites need: reusing the
pass's proof returns the same checked module.
-/

namespace Strata.Dyn

public section

/-- The module check returns a well-formed module with its proof. -/
theorem Module.Raw.check_of_wf {env : Env Unit} [base ≼ env] {α : Type} {m : Module.Raw env α}
    (h : m.WF) : m.check = .ok ⟨m, h⟩ := by
  unfold Module.Raw.check
  split
  · rfl
  · contradiction

end

end Strata.Dyn
