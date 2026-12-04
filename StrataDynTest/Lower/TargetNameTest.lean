/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Base
public import StrataDyn.Exec
public import StrataDyn.Exec.Base
public import StrataDyn.Core.Env
import StrataDyn.DSL
meta import StrataDyn.Core.Admit

set_option autoImplicit false

/-!
# A target's instance takes no name its environment's declarations may

`#dyn_core_env` names the target's instance under the environment's handle (`CoreAims.env.target`),
which no declaration of the environment takes: a source's datatype named `target`, whose handle
is `CoreAims.target`, generates a target, in a public scope as in a private one.
-/

namespace Strata.Dyn.TargetNameTest

/-- A source whose one datatype is named `target`. -/
public environment Aims extends Base where
  namespace aims
  data target where
    | hit
  end aims

public section

#dyn_core_env CoreAims for Aims (policy := { primitives := #[] })

end

example : Core.Target CoreAims.env := inferInstance

#guard (Core.Ref.admitText? CoreAims.env (Core.Target.policy CoreAims.env)).isNone

end Strata.Dyn.TargetNameTest
