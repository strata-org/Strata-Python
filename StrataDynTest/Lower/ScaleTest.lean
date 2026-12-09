/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDynTest.Lower.Table
import StrataDyn.Lower.Invariants
import StrataDyn.DDMRead
meta import StrataDynTest.ScaleTiming
meta import StrataDynTest.Lower.Table
meta import StrataDyn.Lower.Invariants
meta import StrataDyn.DDMRead
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Lowering large functions in linear time

Each test runs a step of the lowering on a function of some size `n` and on one of size `4n`, as
`StrataDynTest/ScaleTest.lean` does (`scalesLinearly`): timed, with `DYN_SCALE_TIME=1`, it fails if
the larger takes 8 times as long as the smaller, or longer, and otherwise it runs each once and
times nothing.  Run the timed tests as `DYN_SCALE_TIME=1 lake lean StrataDynTest/Lower/ScaleTest.lean`.

* `lower`, on one block of `n` raising operations: each fragment's fresh values take the next
  suffix of their stem (`ValueNames`), not one found by reading every name of the function, and
  the blocks the entry reaches are kept by a set.
* `Stage.invariants`, on one loop head of `n` items, facts and gaps in turn, each of which it
  makes a loop invariant: the map of the head's leading definitions is built once for its items,
  and a gap's pending computations are read from the gap before it.
* `Lower.loops`, on `n` loops in a row: the search back from a head's latches stops at the head.

The modules are read before the tests, since the reader runs in `IO`.
-/

namespace Strata.Dyn.LowerScaleTest

open Strata.Dyn.ScaleTiming
open Strata.Dyn.LowerTest

/-- The modules `text m` over `env` for the sizes `scalesLinearly` asks of `fourfold` from `n`: `m`
and `4 m` for `m` from `n` to `n + 2`. -/
private def readSizes (text : Nat → String) (n : Nat) (env : Env Unit := S) [base ≼ env] :
    IO (Nat → Module env Info × Module env Info) := do
  let mut read : Std.HashMap Nat (Module env Info) := {}
  for k in [0:3] do
    for m in [n + k, 4 * (n + k)] do
      match ← Module.read env (text m) "scale.dyn" with
      | .ok module => read := read.insert m module
      | .error e => throw (.userError s!"{m}: {e}")
  let some first := read[n]? | throw (.userError "no module")
  return fun m => (read.getD m first, read.getD (4 * m) first)

/-- One block of `n` raising operations, each of whose exceptional exits returns the error. -/
private def raising (n : Nat) : String :=
  "module scale {\n  func @scale.f(%a.0 : res.Value, %b.0 : res.Value) -> base.Except(res.Value, res.Value) {\n" ++
  "    entry.0(%a.0 : res.Value, %b.0 : res.Value):\n" ++
  String.join ((List.range n).map fun i =>
    s!"      %r.{i} : res.Value = res.intModMayRaise(%a.0, %b.0) ^propagate.0()\n") ++
  s!"      %ok.0 : base.Except(res.Value, res.Value) = base.ok[res.Value, res.Value](%r.{n - 1})\n" ++
  "      ret(%ok.0)\n    propagate.0(%exc.0 : res.Value):\n" ++
  "      %err.0 : base.Except(res.Value, res.Value) = base.error[res.Value, res.Value](%exc.0)\n" ++
  "      ret(%err.0)\n  }\n}"

/-- One loop whose head starts with `n` items over `CoreRes`, a fact and a gap in turn, each the
check and the assumption of a test of its own. -/
private def headItems (n : Nat) : String :=
  "module scale {\n  func @scale.f(%a.0 : core.Value) -> base.Except(core.Value, core.Value) {\n" ++
  "    entry.0(%a.0 : core.Value):\n      jump ^head.0(%a.0)\n" ++
  "    head.0(%x.0 : core.Value):\n" ++
  String.join ((List.range n).map fun i =>
    let (check, assume) := if i % 2 == 0 then ("assertFault", "assumeFact")
      else ("assertUnmodelled", "assumeLowering")
    s!"      %c.{i} : base.Bool = core.isInteger(%x.0)\n" ++
    s!"      %f.{i} : base.Unit = core.{check}(%c.{i})\n      %u.{i} : base.Unit = core.{assume}(%c.{i})\n") ++
  "      %i.0 : base.Bool = core.isInteger(%x.0)\n      branch(%i.0) ^body.0() ^done.0()\n" ++
  "    body.0():\n      jump ^head.0(%x.0)\n    done.0():\n" ++
  "      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%x.0)\n" ++
  "      ret(%ok.0)\n  }\n}"

/-- `n` loops in a row, each a head and a body that jumps back to it. -/
private def loopsInRow (n : Nat) : String :=
  "module scale {\n  func @scale.f(%a.0 : res.Value, %b.0 : res.Value) -> base.Except(res.Value, res.Value) {\n" ++
  "    entry.0(%a.0 : res.Value, %b.0 : res.Value):\n      jump ^head.0()\n" ++
  String.join ((List.range n).map fun i =>
    s!"    head.{i}():\n      %ne.{i} : base.Bool = res.intNe(%a.0, %b.0)\n" ++
    s!"      branch(%ne.{i}) ^body.{i}() ^head.{i + 1}()\n    body.{i}():\n      jump ^head.{i}()\n") ++
  s!"    head.{n}():\n" ++
  "      %ok.0 : base.Except(res.Value, res.Value) = base.ok[res.Value, res.Value](%a.0)\n" ++
  "      ret(%ok.0)\n  }\n}"

-- `lower` on one block of raising operations.
#guard_msgs in
#eval show IO Unit from do
  let sizes ← readSizes raising 125
  scalesLinearly "lower, raising operations" 125 sizes fun m => (lower table (.of m)).isOk

-- `Stage.invariants` on one head with many items, each made a loop invariant.
#guard_msgs in
#eval show IO Unit from do
  let sizes ← readSizes headItems 125 C
  let stage (m : Module C Info) := if h : NoSuccessors m.raw then some ((Lower.Stage.of m).next m h)
    else none
  let invariants (m : Module C Info) (n : Nat) : Bool := match stage m with
    | some s => match s.invariants with
      | .ok s => s.module.raw.funcs.all fun fn => (fn.blocks.foldl (init := 0) fun k b =>
          k + (b.instrs.filter (·.applies (· == Base.loopInvariant.name))).size) == n
      | .error _ => false
    | none => false
  scalesLinearly "Stage.invariants, items at one head" 125
    (fun m => let (s, l) := sizes m; ((s, m), (l, 4 * m)))
    fun (module, n) => invariants module n

-- `Lower.loops` on loops in a row.
#guard_msgs in
#eval show IO Unit from do
  let sizes ← readSizes loopsInRow 50
  scalesLinearly "Lower.loops, loops in a row" 50
    (fun m => let (s, l) := sizes m; ((s, m), (l, 4 * m)))
    fun (module, n) => module.raw.funcs.all fun fn => (Lower.loops fn.blocks).size == n

end Strata.Dyn.LowerScaleTest
