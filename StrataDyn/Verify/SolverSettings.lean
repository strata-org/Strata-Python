/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

set_option autoImplicit false

/-!
# The solver's settings, as a report shows them

`Solver` holds the name and version of the solver that the verifier ran, and the settings of its
queries, so that a report shows them. The stage that runs the verifier builds it from its own
constants.
-/

namespace Strata.Dyn.Verify

public section

@[expose] section

/-- The solver that a run used, and its settings: the time limit of each of the verifier's queries,
and whether the verifier ran it incrementally. -/
structure Solver where
  name : String
  /-- The first line of the solver's `--version`. -/
  version : String
  /-- The time limit of each of the verifier's queries, in seconds. -/
  timeoutSeconds : Nat
  /-- Whether the verifier ran the solver incrementally. -/
  incremental : Bool
  deriving DecidableEq, Repr, Inhabited

end

end -- public section

end Strata.Dyn.Verify
