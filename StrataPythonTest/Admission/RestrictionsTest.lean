/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Restrictions
meta import StrataPython.Admission.Restrictions

/-! # Tests of the stub rule's classifications and limits (CGEN-10), and of CMPR-1's messages

The classifications cover every builtin and every `typing` member that the pass admits, so that a
newly admitted generic can't escape the check unclassified.
-/

namespace StrataPython.Admission.RestrictionsTest

open StrataPython.Admission
open StrataDDM (SourceRange)

#guard admittedBuiltins.all (builtinGeneric? · |>.isSome)
#guard ((admittedMembers? "typing").getD []).all (typingGeneric? · |>.isSome)
#guard ["list", "dict", "set", "tuple"].all (builtinGeneric? · == some true)
#guard ["List", "Dict", "Set", "Tuple", "Optional", "Union"].all (typingGeneric? · == some true)
#guard builtinGeneric? "int" == some false
#guard typingGeneric? "Any" == some false

/-! The size limits of the stub rule's walk, which no test program reaches: they bound the work,
and running out makes the type open. -/

private def intName : StrataPython.expr SourceRange :=
  .Name SourceRange.none ⟨SourceRange.none, "int"⟩ (.Load SourceRange.none)

#guard match typeTarget (programInfo #[]) 0 "m" (.inr intName) with
  | .unfollowed why => why == "a chain of aliases too long to follow"
  | _ => false
#guard match openParts (programInfo #[]) "m" intName (limit? := some 0) with
  | #[{ reason := .unfollowed why, .. }] => why == "a type too large to follow"
  | _ => false
#guard (openParts (programInfo #[]) "m" intName).isEmpty

-- `C` has the subclass `D`, which has the subclass `E`: the walk needs three rounds, and with
-- fewer it gives up rather than miss a subclass.
private def chain : ProgramInfo :=
  { programInfo #[] with subclasses := Std.HashMap.ofList [("m:C", #[("m", "D")]), ("m:D", #[("m", "E")])] }
#guard subclassesOf chain "m" "C" (rounds? := some 3) == some #[("m", "D"), ("m", "E")]
#guard subclassesOf chain "m" "C" (rounds? := some 2) == none

/-! CMPR-1 on a comprehension without a `for` clause, which the parser never gives: every form
rejects it. `RestrictionsProps.lean` proves which clauses each form admits. -/

#guard comprehensionShapeProblem .list [] == some "a list comprehension without a for clause"
#guard comprehensionShapeProblem .generator [] == some "a generator expression without a for clause"
#guard comprehensionShapeProblem .dict [] == some "a dict comprehension without a for clause"

-- The builtin functions that the annotation rules know, as `builtinFunctions` derives them.
#guard builtinFunctions == ["all", "any", "delattr", "getattr", "hasattr", "id", "isinstance",
  "iter", "len", "max", "min", "next", "print", "setattr", "sorted", "sum"]

end StrataPython.Admission.RestrictionsTest
