/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.Table
public import StrataDynTest.Lower.ToyCore
public import StrataDyn.DDMRead
public import StrataDyn.Exec.Run
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The residual modules and the differential runner the lowering tests share

Three residual modules over `Res`: `gcd`, a loop with a join and the nonzero fact checked;
`unguarded_mod`, a raising operation whose exit carries a payload; and `guarded_mod`, the same
behind a guard, so the exceptional exit is dead.  `agreement` runs the source and a stage over
`CoreRes` on a grid of integer inputs, divisors of both signs and zero included, and reports
whether they agree on every one: an integer returned, the exception raised, or a fault.  Only an
exact stage is run (`Lower.Stage.exact`): a gap is for verification only, and Dyn's
engine skips the loop invariants of a monitored one.
-/

namespace Strata.Dyn.LowerTest

open Strata.Dyn.Exec
open Strata.Dyn.ToyCore (nm)

/-- What a run of either module is seen to do. -/
public inductive Observation where
  | returned (value : Int)
  | raised
  | fault (f : String)
  | unexpected
  deriving Repr, BEq

private def observeRes (out : Outcome ResSem.model) : Observation :=
  match out.result with
  | .fault f => .fault (repr f).pretty
  | .ok _ =>
    match out.read? (Except ResValue ResValue) with
    | some (.ok (.integer n)) => .returned n
    | some (.error .zeroDivisionError) => .raised
    | _ => .unexpected

private def observeCore (out : Outcome CoreResSem.model) : Observation :=
  match out.result with
  | .fault f => .fault (repr f).pretty
  | .ok _ =>
    match out.read? (Except CoreRes.Value.Val CoreRes.Value.Val) with
    | some (.ok (.integer n)) => .returned n
    | some (.error .exceptional) => .raised
    | _ => .unexpected

/-- Function `f` of `m`, prepared, as a runner on integer inputs. -/
private def runnerRes {α : Type} (m : Module Res.env α) (f : Name) :
    Except Fault (Array Int → Observation) := do
  let ⟨_, wf, index⟩ ← prepare ResSem.model m f
  return fun inputs => observeRes (runPrepared wf index
    (inputs.map fun n => ResSem.model.arg (ResValue.integer n) Run) 10000 fun _ => 0)

private def runnerCore {α : Type} (m : Module CoreRes.env α) (f : Name) :
    Except Fault (Array Int → Observation) := do
  let ⟨_, wf, index⟩ ← prepare CoreResSem.model m f
  return fun inputs => observeCore (runPrepared wf index
    (inputs.map fun n => CoreResSem.model.arg (CoreRes.Value.Val.integer n) Run) 10000 fun _ => 0)

/-- Pairs `(a, b)` with `a` in `[-7, 7]`, `b` in `[-3, 3]`, and a few large ones. -/
public def grid : Array (Array Int) := Id.run do
  let mut out := #[]
  for a in [0:15] do
    for b in [0:7] do
      out := out.push #[(a : Int) - 7, (b : Int) - 3]
  out ++ #[#[10 ^ 20, -7], #[-(10 ^ 20), 3], #[10 ^ 20 + 1, 10 ^ 20], #[12, 0], #[0, 0]]

/-- Run function `f` of the source `m` and of the stage `s` on the grid and report whether they
agree on every input; only an exact stage is run (`Stage.exact`): an approximate one is for
verification only, and a run of a monitored one on Dyn's engine, which skips loop invariants,
need not be the source's. -/
public def agreement {α β : Type} {P : Module.Raw CoreRes.env β → Prop} (m : Module Res.env α)
    (f : Name) (s : Lower.Stage CoreRes.env β P) : IO Unit := do
  unless s.exact do
    IO.println s!"{if s.approximate then "approximate" else "monitored"}: not executed"
    return
  match runnerRes m f, runnerCore s.module f with
  | .ok src, .ok tgt =>
    let disagree := grid.filter fun inputs => src inputs != tgt inputs
    if disagree.isEmpty then IO.println s!"agree on {grid.size} inputs"
    else for inputs in disagree do
      IO.println s!"{inputs}: source {repr (src inputs)}, target {repr (tgt inputs)}"
  | .error e, _ => IO.println s!"source: {repr e}"
  | _, .error e => IO.println s!"target: {repr e}"

/-- `gcd`: a loop with a join, the nonzero fact checked. -/
public def gcd := "module gcd {
  func @gcd.gcd(%a.0 : res.Value, %b.0 : res.Value) -> base.Except(res.Value, res.Value) {
    entry.0(%a.0 : res.Value, %b.0 : res.Value):
      jump ^pre.0()
    pre.0():
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : res.Value, %b.1 : res.Value):
      %zero.0 : res.Value = res.intLit(0)
      %ne.0 : base.Bool = res.intNe(%b.1, %zero.0)
      branch(%ne.0) ^body.0() ^normal.0()
    body.0():
      %t.0 : res.Value = res.intMod(%a.1, %b.1)
      jump ^latch.0(%b.1, %t.0)
    latch.0(%a.2 : res.Value, %b.2 : res.Value):
      jump ^head.0(%a.2, %b.2)
    normal.0():
      %k.0 : res.Completion = res.completionNormal
      jump ^done.0(%k.0)
    done.0(%k.1 : res.Completion):
      res.Completion.case(%k.1) ^after.0() ^dead.0() ^dead.1() ^dead.2() ^dead.3()
    after.0():
      %k.2 : res.Completion = res.completionReturn(%a.1)
      jump ^post.0(%k.2)
    dead.0(%v.0 : res.Value):
      unreachable
    dead.1(%e.0 : res.Value):
      unreachable
    dead.2():
      unreachable
    dead.3():
      unreachable
    post.0(%k.3 : res.Completion):
      res.Completion.case(%k.3) ^dead.4() ^ret.0() ^raise.0() ^dead.5() ^dead.6()
    dead.4():
      unreachable
    ret.0(%v.1 : res.Value):
      %ok.0 : base.Except(res.Value, res.Value) = base.ok[res.Value, res.Value](%v.1)
      ret(%ok.0)
    raise.0(%e.1 : res.Value):
      %err.0 : base.Except(res.Value, res.Value) = base.error[res.Value, res.Value](%e.1)
      ret(%err.0)
    dead.5():
      unreachable
    dead.6():
      unreachable
  }
}"

/-- `unguarded_mod`: a raising operation whose exit carries a payload. -/
public def unguardedMod := "module unguarded_mod {
  func @unguarded_mod.unguarded_mod(%a.0 : res.Value, %b.0 : res.Value) -> base.Except(res.Value, res.Value) {
    entry.0(%a.0 : res.Value, %b.0 : res.Value):
      jump ^body.0()
    body.0():
      %r.0 : res.Value = res.intModMayRaise(%a.0, %b.0) ^propagate.0()
      %k.0 : res.Completion = res.completionReturn(%r.0)
      jump ^post.0(%k.0)
    propagate.0(%exc.0 : res.Value):
      %k.1 : res.Completion = res.completionRaise(%exc.0)
      jump ^post.0(%k.1)
    post.0(%k.2 : res.Completion):
      res.Completion.case(%k.2) ^dead.0() ^ret.0() ^raise.0() ^dead.1() ^dead.2()
    dead.0():
      unreachable
    ret.0(%v.0 : res.Value):
      %ok.0 : base.Except(res.Value, res.Value) = base.ok[res.Value, res.Value](%v.0)
      ret(%ok.0)
    raise.0(%e.0 : res.Value):
      %err.0 : base.Except(res.Value, res.Value) = base.error[res.Value, res.Value](%e.0)
      ret(%err.0)
    dead.1():
      unreachable
    dead.2():
      unreachable
  }
}"

/-- `guarded_mod`: the raising operation behind a guard, so the exceptional exit is dead. -/
public def guardedMod := "module guarded_mod {
  func @guarded_mod.guarded_mod(%a.0 : res.Value, %b.0 : res.Value) -> base.Except(res.Value, res.Value) {
    entry.0(%a.0 : res.Value, %b.0 : res.Value):
      jump ^body.0()
    body.0():
      %zero.0 : res.Value = res.intLit(0)
      %ne.0 : base.Bool = res.intNe(%b.0, %zero.0)
      branch(%ne.0) ^then.0() ^else.0()
    then.0():
      %r.0 : res.Value = res.intModMayRaise(%a.0, %b.0) ^propagate.0()
      %k.0 : res.Completion = res.completionReturn(%r.0)
      jump ^post.0(%k.0)
    else.0():
      %zero.1 : res.Value = res.intLit(0)
      %k.1 : res.Completion = res.completionReturn(%zero.1)
      jump ^post.0(%k.1)
    propagate.0(%exc.0 : res.Value):
      %k.2 : res.Completion = res.completionRaise(%exc.0)
      jump ^post.0(%k.2)
    post.0(%k.3 : res.Completion):
      res.Completion.case(%k.3) ^dead.0() ^ret.0() ^raise.0() ^dead.1() ^dead.2()
    dead.0():
      unreachable
    ret.0(%v.0 : res.Value):
      %ok.0 : base.Except(res.Value, res.Value) = base.ok[res.Value, res.Value](%v.0)
      ret(%ok.0)
    raise.0(%e.0 : res.Value):
      %err.0 : base.Except(res.Value, res.Value) = base.error[res.Value, res.Value](%e.0)
      ret(%err.0)
    dead.1():
      unreachable
    dead.2():
      unreachable
  }
}"

end Strata.Dyn.LowerTest
