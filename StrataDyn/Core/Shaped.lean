/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Core.Vocab

set_option autoImplicit false

/-!
# Core-shaped environments

An environment is Core-shaped when every operation it declares beyond the base is one Core has a
form for: an instruction that returns a value, which then has no successors, so that its result
exists before control moves, or a terminator, such as a datatype's case instruction, whose
successors the case lowering turns into tester branches. Regions belong only to the logical
binders (`logicalOwner`): `core.forallInt`, `core.forallIntFree`, `core.forallIntTrigger` and
`core.forallIntTriggers` over the integers and `core.forallStrTrigger` and `core.forallStrFree`
over the strings, not
computational owners. The base's own
`old`, `jump` and `branch` are exempt: `Base ≼` holds of every Core-shaped environment, and the
generic passes still name the base's control.

`CoreShaped` decides it over `Env.entries`.  The environments `#dyn_core_env` generates satisfy
it by construction, and the tests check each one.
-/

namespace Strata.Dyn.Core

/-- Whether every operation `env` declares beyond the base either returns no value or has no
successors, and only logical binders have regions. -/
public def CoreShaped (env : Env Unit) : Bool :=
  env.entries.all fun
    | .insn (isig := isig) r =>
      (base.get? r.name).isSome ||
        ((isig.regions.isEmpty || logicalOwner r.name) &&
          (isig.returnType.isNone || isig.succs.isEmpty))
    | _ => true

end Strata.Dyn.Core
