/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataPython.Dyn.ScopeProps
import StrataPython.Admission.PyLateV0.FsetProps
import StrataPython.Admission.PyLateV0.Syntax.CheckProps

/-! # The theorems about three linear steps of the admission check use only the standard axioms

Three steps of the admission check take linear time, and these theorems show that each gives what
its quadratic version gave: the scope pass's leaf statements (`compiledStmt_walksWhole`), PyLate
v0's lowering of a module (`lowerModule_eq_ref`), and its set of the functions that it analysed
(`tracks_empty`, `tracks_fsetInsert`, `Tracks.contains_eq`, `Tracks.isEmpty_eq`). No other theorem
uses them, so these checks are what would show an axiom that one of them came to depend on. -/

/-- info: 'StrataPython.Dyn.PyScope.compiledStmt_walksWhole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StrataPython.Dyn.PyScope.compiledStmt_walksWhole

/--
info: 'StrataPython.Admission.PyLateV0.lowerModule_eq_ref' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms StrataPython.Admission.PyLateV0.lowerModule_eq_ref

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
