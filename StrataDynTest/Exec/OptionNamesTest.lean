/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Base
public import StrataDyn.Exec
public import StrataDyn.Exec.Base
import StrataDyn.Env.WF
import StrataDyn.DSL

set_option autoImplicit false

/-!
# Constructors named `none` and `some`

`#dyn_sem_table` declares each operation's wrapper and entry under the operation's name, so Lean
elaborates the generated terms with that name's prefix open, and a constructor named `none` or
`some` would shadow `Option`'s in the entries that follow it.  The table of an environment with
both constructors is generated and complete.
-/

namespace Strata.Dyn.ExecTest.OptionNamesTest

/-- A datatype whose constructors are named as `Option`'s are. -/
public environment Opt extends Base where
  namespace opt
  open base
  data Maybe where
    | none
    | some (value : Int)
  pure insn none_ as "noneLit" : Maybe
  end opt

#dyn_types Opt

namespace OptRules

@[expose] public section

@[dyn_sem Opt.none_] def none_ : Opt.Maybe.Val := .none

end

end OptRules

public section

#guard_msgs in
#dyn_sem_table OptSem for Opt

end

/--
info: type opt.Maybe ↦ Opt.Maybe.Val (generated)
op opt.none: derived constructor of opt.Maybe
op opt.some: derived constructor of opt.Maybe
op opt.Maybe.case: derived case of opt.Maybe
op opt.noneLit ↦ OptRules.none_ (pure)
0 missing, and 0 in ancestors
-/
#guard_msgs in
#dyn_coverage Opt

end Strata.Dyn.ExecTest.OptionNamesTest
