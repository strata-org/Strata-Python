/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Concrete
-- The `#guard`s below run as compiled code.
meta import StrataPython.Dyn.Sem.Concrete
-- For the check of the swap.
meta import Lean.Compiler.CSimpAttr

set_option autoImplicit false

/-!
# The rule monad's views of identity and of an immediate

`PyPure.identicalFast?` lets a loop over a value's members skip a member that is the same value
without a request.  At the rule monad it gives no answer for two tuples, two strs or two bytes,
whose identity is never `.yes` and would walk both values, so that a search for the first members
that differ doesn't walk them twice.  It gives none for a loop-invariant marker either, so that a
loop runs the step that stops with a gap on it.

`PyPure.immViewFast?` lets a loop over a call's keywords take a key that is exactly a `str` without
a request.  At the rule monad it gives the immediate of a `str` and of an `int`, and none for an
object (a `str` subclass's instance included), an unassigned value, and a symbolic hash and a
loop-invariant marker, on which `immView` stops with a gap.
-/

namespace StrataPython.Dyn.Sem.FastViewsTest

open Strata.Dyn.Exec StrataPython.Dyn.Sem

variable {σ : Type} [Store σ] [Decode σ]

example : PyPure.identicalFast? (m := PyM σ .pure true)
    (Value.tuple #[.int 1]) (.tuple #[.int 1]) = none := rfl
example : PyPure.identicalFast? (m := PyM σ .pure true)
    (Value.str (.ofString "a")) (.str (.ofString "a")) = none := rfl
example : PyPure.identicalFast? (m := PyM σ .pure true) (Value.int 1) (.int 1) =
    some ((Value.int 1).identical (.int 1)) := rfl
example : PyPure.identicalFast? (m := PyM σ .pure true)
    (Value.marker "loop_invariant") (.marker "loop_invariant") = none := rfl
example : PyPure.identicalFast? (m := PyM σ .pure true) (Value.int 1) (.marker "OLD") = none :=
  rfl

example : PyPure.immViewFast? (m := PyM σ .pure true) (Value.str (.ofString "a")) =
    some (.str (.ofString "a")) := rfl
example : PyPure.immViewFast? (m := PyM σ .pure true) (Value.int 1) = some (.int 1) := rfl
example : PyPure.immViewFast? (m := PyM σ .pure true) (Value.obj 0) = none := rfl
example : PyPure.immViewFast? (m := PyM σ .pure true) (Value.undef "x") = none := rfl
example (src : HashSrc) : PyPure.immViewFast? (m := PyM σ .pure true) (Value.symHash src) = none :=
  rfl
example : PyPure.immViewFast? (m := PyM σ .pure true) (Value.marker "loop_invariant") = none := rfl

/-! ## The key class of a key, with one walk

Compiled code runs `Prim.keyClassOfFast` in place of `Prim.keyClassOf`.  On a tuple or a slice it
walks the key once with `Prim.keyWalk`, which gathers the objects inside it in the order in which
`keyClassOf` reads their classes and joins the classes of the other values, and then reads the class
of each object. -/

/-- `n` tuples of one member around `x`. -/
def nest : Nat → Value → Value
  | 0, x => x
  | n + 1, x => .tuple #[nest n x]

#guard Prim.keyWalk (nest 900 (.int 1)) (.builtin, #[]) == (.builtin, #[])
#guard Prim.keyWalk (nest 900 (.symHash (.addr 3))) (.builtin, #[]) == (.symHash, #[])
#guard Prim.keyWalk (.tuple #[.obj 2, nest 3 (.symHash (.addr 3)),
    .slice (.obj 0) .none (nest 2 (.obj 1))]) (.builtin, #[]) == (.symHash, #[2, 0, 1])
#guard Prim.keyWalk (.tuple #[.int 1, .obj 4]) (.user, #[7]) == (.user, #[7, 4])

open Lean in
run_meta do
  let swapped ← Compiler.CSimp.replaceConstant? (← getEnv) (mkConst ``Prim.keyClassOf)
  unless swapped.any (·.isConstOf ``Prim.keyClassOfFast) do
    throwError "compiled code runs Prim.keyClassOf, not Prim.keyClassOfFast"

end StrataPython.Dyn.Sem.FastViewsTest
