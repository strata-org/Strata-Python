/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

/-! # A loop that counts heartbeats only in Lean's interpreter

The heartbeat checks of the admission pass (`StrataPythonTest/Admission/Speed.lean`) need the
pass's code to run in Lean's interpreter, and run `uint64Steps` to check that. The loop is in the
`StrataPython` library, which holds all of the pass's code, its copy of PyLate v0 included, so that
it runs compiled whenever that code does: in a compiled executable, or when the library's native
code is loaded.
-/

namespace StrataPython.Admission

/-- `n` steps of a multiply-and-add on a `UInt64`, from `seed`. Compiled code keeps the `UInt64`
unboxed and allocates nothing, but Lean's interpreter boxes it at each step, so that the steps
count heartbeats only there. -/
public def uint64Steps (n : Nat) (seed : UInt64) : UInt64 := Id.run do
  let mut acc := seed
  for i in [0:n] do
    acc := acc * 6364136223846793005 + i.toUInt64
  return acc

end StrataPython.Admission
