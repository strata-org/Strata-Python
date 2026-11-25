/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Languages.Core.Verifier
public import Strata.Transform.CallElim
public import StrataDyn.Verify.Result

set_option autoImplicit false

/-!
# Strata's results of a Core program

A front end that lowers to Strata Core and runs Strata's verifier on the program reads two things
from each result:
- `siteOfMd`: the site of the source that a result's metadata names;
- `requiresLabelOf`: the `requires` clause whose check at a call has a given label, from Strata's
  call-elimination label `$__callElimAssert_<clause>_<n>` (`callElimPrefix`).
-/

namespace Strata.Dyn.Verify

public section

@[expose] section

/-! ## Sites in Core metadata -/

/-- The site that metadata `md` names: its file range's file is the module, and its range is a byte
range of the module's source. -/
def siteOfMd (md : Imperative.MetaData Core.Expression) : Option Site :=
  match Imperative.getFileRange md with
  | some { file := .file m, range } => some { module := m, start := range.start.byteIdx, stop := range.stop.byteIdx }
  | none => none

/-! ## Results -/

/-- The prefix of the label of the check of a callee's `requires` at a call: Strata's call
elimination's own (`$__callElimAssert_`). -/
def callElimPrefix : String := Core.CallElim.callElimAssertPrefix

/-- The label of the `requires` clause whose check at a call has the label `l`, if `l` is such a
label: `$__callElimAssert_<clause>_<n>`, with a number `n`. -/
def requiresLabelOf (l : String) : Option String := do
  let rest ← (l.dropPrefix? callElimPrefix).map (·.toString)
  let parts := rest.splitOn "_"
  let n ← parts.getLast?
  guard (parts.length ≥ 2 && !n.isEmpty && n.all Char.isDigit)
  return "_".intercalate parts.dropLast

end

end -- public section

end Strata.Dyn.Verify
