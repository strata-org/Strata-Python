/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Convert.Types
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Core's checker on the emitted program

The emitted program, type checked by Core's own checker (`check`).
-/

namespace Strata.Dyn

@[expose] public section

namespace Convert

open Lambda

/-- The emitted program `built` of the module named `module`, type checked by Core's own checker
from Core's context, and returned exactly as the checker returned it.  The checker must return the
emitted program unchanged: what is known of the program returned, Core's account of what it checked,
then holds of the program emitted, and what is known of the emitted program holds of the one
returned. -/
def check {α : Type} (module : Name) (built : Converted α) : Except Error (Converted α) := do
  let error (reason : Reason) : Error := { function := module, reason }
  let tenv ← (Core.Factory.typeCheck programContext Lambda.TEnv.default).mapError
    fun f => error (.internal s!"Core's factory does not type check: {f}")
  let (program, _) ← (Core.Program.typeCheck programContext tenv built.program).mapError
    fun msg => error (.coreRejects (toString msg))
  if program ≠ built.program then
    throw (error (.internal "Core's checker returned a program other than the one emitted"))
  return { built with program }

end Convert

end

end Strata.Dyn
