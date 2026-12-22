/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.ArithProps

set_option autoImplicit false

/-!
# The axioms of the powers with a modulus

The key theorems of `ArithProps.lean` use only Lean's standard axioms.  `ArithTest.lean` pins the
results of `intSlotPowMod` against CPython.
-/

namespace StrataPython.Dyn.Sem.ArithPropsTest

open StrataPython.Dyn.Sem.Arith

/--
info: 'StrataPython.Dyn.Sem.Arith.invMod_eq_find' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms invMod_eq_find

/--
info: 'StrataPython.Dyn.Sem.Arith.intPowMod_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms intPowMod_eq

/--
info: 'StrataPython.Dyn.Sem.Arith.intSlotPowMod_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms intSlotPowMod_eq

end StrataPython.Dyn.Sem.ArithPropsTest
