/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDyn.Core.Heap
import StrataDyn.Lower.Invariants

/-!
# The axioms of the lowering's `@[csimp]` lemmas

Compiled code runs the right-hand side of a `@[csimp]` lemma in place of its left, and Lean
accepts the attribute even on an axiom or a lemma proved with `sorry`.  So each such lemma of
the lowering must be a theorem that rests on Lean's standard axioms only, as
`StrataDynTest/CanonicalTest.lean` checks of the canonical form's.
-/

namespace Strata.Dyn.LowerCsimpTest

/-- info: 'Strata.Dyn.Core.Policy.heapOp?_eq_heapOpGuarded?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Core.Policy.heapOp?_eq_heapOpGuarded?

/-- info: 'Strata.Dyn.Lower.Stage.unlooped_eq_unloopedFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lower.Stage.unlooped_eq_unloopedFast

end Strata.Dyn.LowerCsimpTest
