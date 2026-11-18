/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Analysis
meta import StrataPython.Admission.Analysis

/-! # Unit tests of running PyLate v0 for the admission pass -/

namespace StrataPython.Admission.AnalysisTest

-- The obligation kinds under which PyLate v0's results stand, and those that keep them back.
#guard factsStandUnder "bounds" && factsStandUnder "abort:TypeError"
#guard !factsStandUnder "skipped-user-code" && !factsStandUnder "unreported-outcome" &&
  !factsStandUnder "keys-maybe-changed"
-- No stage checks what outside code passes a root function, so no result stands under it.
#guard !factsStandUnder "param-exact-class" && !factsStandUnder "param-alias"
#guard !checkableKinds.any (fun (k, _) => isRootParameterKind k)
#guard isRootParameterKind "param-exact-class" && isRootParameterKind "param-alias" &&
  !isRootParameterKind "bounds" && !isRootParameterKind "param-annotation"

end StrataPython.Admission.AnalysisTest
