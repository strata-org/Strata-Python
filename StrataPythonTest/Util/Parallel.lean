/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

/-! # Running tests in parallel

`mapBounded` runs a function on many items, with a bounded number of them at once. It imports
nothing, so that any test can use it without waiting for a large library to build. -/

public meta section

namespace StrataPython.Parallel

/-- Run `f` on each item, with at most `workers` (and at least one) running at once, and keep the
results in order. Each worker takes the next item as soon as it is free. The workers are dedicated
threads, since they mostly wait on subprocesses. -/
def mapBounded {α β : Type} [Inhabited β] (workers : Nat) (xs : Array α) (f : α → IO β) :
    IO (Array β) := do
  let next ← IO.mkRef 0
  let out ← IO.mkRef (Array.replicate xs.size (default : β))
  let worker : IO Unit := do
    repeat
      let i ← next.modifyGet fun i => (i, i + 1)
      if h : i < xs.size then
        let y ← f xs[i]
        out.modify (·.setIfInBounds i y)
      else break
  let tasks ← (List.range (max workers 1)).mapM fun _ => IO.asTask worker (prio := .dedicated)
  for t in tasks do
    IO.ofExcept (← IO.wait t)
  out.get

end StrataPython.Parallel

end
