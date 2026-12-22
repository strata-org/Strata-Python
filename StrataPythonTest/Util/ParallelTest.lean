/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPythonTest.Util.Parallel

/-! # Running a function on many items with a bounded number of workers

`Parallel.mapBounded` keeps the results in the items' order, runs at most its number of workers at
once (one at a time when it is given 0 workers), and passes an error that one item throws to its
caller. -/

namespace StrataPython.ParallelTest

open StrataPython.Parallel

/-- The results of `mapBounded workers` on the items `0` to `n - 1`, each of which doubles its
item after a sleep of 2 ms, and the most items that ran at once. -/
private meta def doubled (workers n : Nat) : IO (Array Nat × Nat) := do
  let running ← IO.mkRef 0
  let most ← IO.mkRef 0
  let results ← mapBounded workers (Array.range n) fun i => do
    let now ← running.modifyGet fun r => (r + 1, r + 1)
    most.modify (max now)
    IO.sleep 2
    running.modify (· - 1)
    return 2 * i
  return (results, ← most.get)

/-- info: true -/
#guard_msgs in
#eval do
  let (results, most) ← doubled 3 20
  return results == (Array.range 20).map (2 * ·) && most ≤ 3

/-- info: true -/
#guard_msgs in
#eval do
  let (results, most) ← doubled 0 5
  return results == #[0, 2, 4, 6, 8] && most ≤ 1

/-- info: true -/
#guard_msgs in
#eval do
  let (results, most) ← doubled 3 0
  return results.isEmpty && most == 0

/-- info: true -/
#guard_msgs in
#eval do
  let (results, most) ← doubled 8 2
  return results == #[0, 2] && most ≤ 2

/-- info: "item 7 failed" -/
#guard_msgs in
#eval do
  try
    let _ ← mapBounded 3 (Array.range 20) fun i => do
      if i == 7 then throw <| IO.userError s!"item {i} failed"
      return i
    return "no error"
  catch e => return toString e

end StrataPython.ParallelTest
