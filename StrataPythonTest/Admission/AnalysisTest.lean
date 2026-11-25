/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Analysis
public import StrataPython.Admission.Classes
meta import StrataPython.Admission.Analysis
meta import StrataPython.Admission.Classes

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

/-! The names that `typing-name-binding` protects are those that PyLate v0's reader reads by their
spelling: every other typing name that the reader or the pass admits reads as a plain name, alone
and subscripted, with no tags of its own. So a reader that starts to read a new name by its
spelling fails this test until the rule protects it. -/

private def pp : PyLateV0.Pos := {}

private def nameE (n : String) : PyLateV0.PyExpr := .Name pp ⟨pp, n⟩ (.Load pp)

private def readsPlainly (n : String) : Bool :=
  (match PyLateV0.parseAnn (nameE n) with
    | .atom x => x == n
    | _ => false) &&
  (match PyLateV0.parseAnn (.Subscript pp (nameE n) (nameE "int") (.Load pp)) with
    | .generic x _ _ => x == n
    | _ => false) &&
  (PyLateV0.annAtomTags {} n).isNone

#guard (PyLateV0.typingWhitelist ++ ((admittedMembers? "typing").getD [])).all fun n =>
  pyLateSpelledNames.contains n || readsPlainly n
-- `typing` is read by its spelling as the base of `typing.Any`, and `TypedDict` as a class's base.
#guard pyLateSpelledNames.all fun n => n == "typing" || n == "TypedDict" || !readsPlainly n

end StrataPython.Admission.AnalysisTest
