/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.Envs
public import StrataDyn.Core.Shaped
import StrataDyn.Env.WF
meta import StrataDynTest.Lower.Envs
meta import StrataDyn.Core.Shaped

set_option autoImplicit false

/-!
# The generated Core-shaped environment

What `#dyn_core_env CoreRes for Res` declares: the policy's `core.Value`, the image of
`res.Completion` with the same constructors, and a tester per constructor and a guarded selector
per field, every one with a rule; `Base ≼ CoreRes.env`; and the environment is Core-shaped.
-/

namespace Strata.Dyn.LowerTest

example : base ≼ CoreRes.env := inferInstance

/--
info: type core.Value ↦ CoreRes.Value.Val (generated)
type core.Completion ↦ CoreRes.Completion.Val (generated)
op core.integer: derived constructor of core.Value
op core.exceptional: derived constructor of core.Value
op core.Value.case: derived case of core.Value
op core.completionNormal: derived constructor of core.Completion
op core.completionReturn: derived constructor of core.Completion
op core.completionRaise: derived constructor of core.Completion
op core.completionBreak: derived constructor of core.Completion
op core.completionContinue: derived constructor of core.Completion
op core.Completion.case: derived case of core.Completion
op core.isInteger ↦ CoreResRules.isInteger (pure)
op core.getInteger_value ↦ CoreResRules.getInteger_value
op core.isExceptional ↦ CoreResRules.isExceptional (pure)
op core.initialValue ↦ CoreResRules.initialValue (pure)
op core.isCompletionNormal ↦ CoreResRules.isCompletionNormal (pure)
op core.isCompletionReturn ↦ CoreResRules.isCompletionReturn (pure)
op core.getCompletionReturn_value ↦ CoreResRules.getCompletionReturn_value
op core.isCompletionRaise ↦ CoreResRules.isCompletionRaise (pure)
op core.getCompletionRaise_error ↦ CoreResRules.getCompletionRaise_error
op core.isCompletionBreak ↦ CoreResRules.isCompletionBreak (pure)
op core.isCompletionContinue ↦ CoreResRules.isCompletionContinue (pure)
op core.initialCompletion ↦ CoreResRules.initialCompletion (pure)
0 missing, and 0 in ancestors
-/
#guard_msgs in
#dyn_coverage CoreRes

-- The image keeps the source's constructor names and field types, mapped.
#guard (CoreRes.Completion.completionReturn.sig (e := CoreRes.env)).argTypes.toList.map
    (·.type.toRaw) == [TypeExpr.Raw.app (resPolicy.targetName "Value") #[]]

-- No operation beyond the base returns a value and has successors, and none has regions.
#guard Core.CoreShaped CoreRes.env

-- The hand-written source is not Core-shaped: `res.intModMayRaise` returns a value and has a
-- successor.
#guard !Core.CoreShaped Res.env

end Strata.Dyn.LowerTest
