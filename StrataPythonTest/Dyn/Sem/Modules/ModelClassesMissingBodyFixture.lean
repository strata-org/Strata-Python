/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

/-! # An exported name with an unexported body for the registry audit -/

namespace StrataPython.Dyn.Sem.Modules.ModelClassesMissingBodyFixture

/-- The registry audit must not silently skip this definition in an ordinary import. -/
public def hidden : Nat := 0

end StrataPython.Dyn.Sem.Modules.ModelClassesMissingBodyFixture
