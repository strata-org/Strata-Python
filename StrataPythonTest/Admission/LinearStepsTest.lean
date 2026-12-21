/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataPython.Dyn.ScopeProps
import StrataPython.Admission.PyLateV0.FsetProps

/-! # The theorems about two linear steps of the admission check use only the standard axioms

On a statement without a body or an annotation, the scope pass's `compiledStmt` appends the
nodes that `AstWalk.walkStmt` appends (`compiledStmt_walksWhole`). A hash set built by the same
inserts as a list answers `contains` and `isEmpty` as the list does (`tracks_empty`,
`tracks_fsetInsert`, `Tracks.contains_eq`, `Tracks.isEmpty_eq`). PyLate v0's run keeps the names
of the functions and methods that it analysed in a hash set (`Actx.called`), but no theorem is
about that set itself. No other check prints the axioms of these theorems, so these checks are what
would show an axiom that one of them came to depend on. -/

/-- info: 'StrataPython.Dyn.PyScope.compiledStmt_walksWhole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StrataPython.Dyn.PyScope.compiledStmt_walksWhole

/--
info: 'StrataPython.Admission.PyLateV0.Fset.tracks_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StrataPython.Admission.PyLateV0.Fset.tracks_empty

/--
info: 'StrataPython.Admission.PyLateV0.Fset.tracks_fsetInsert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StrataPython.Admission.PyLateV0.Fset.tracks_fsetInsert

/--
info: 'StrataPython.Admission.PyLateV0.Fset.Tracks.contains_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StrataPython.Admission.PyLateV0.Fset.Tracks.contains_eq

/--
info: 'StrataPython.Admission.PyLateV0.Fset.Tracks.isEmpty_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StrataPython.Admission.PyLateV0.Fset.Tracks.isEmpty_eq
