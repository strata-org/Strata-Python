/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Regions
public import StrataDyn.DDMRead
public import StrataDyn.Exec
public import StrataDyn.Exec.Base
public import StrataDyn.Exec.Run
public import StrataDyn.Lower.Pipeline
public import StrataDynTest.Lower.ToyEnv
import StrataDyn.Env.WF
import StrataDyn.DSL
-- The reader, the pass and the engine run as compiled code below.
meta import StrataDyn.Lower.Regions
meta import StrataDyn.DDMRead
meta import StrataDyn.Exec
meta import StrataDyn.Exec.Base
meta import StrataDyn.Exec.Run
meta import StrataDyn.Lower.Pipeline
meta import StrataDynTest.Lower.ToyEnv
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The regions the chain keeps, on a small environment

`Loops` has two region owners over the base: `sumTo`, which runs its body on `0, …, n - 1` and
sums the results, and `twice`, which runs its body on `0` and then on `1` and returns the second
result.  `regions` keeps the regions of the owners its caller retains and refuses any other, at
the first, at any depth; a terminal operation with regions it refuses whatever is retained.  The
environment and its runner also serve the inliner's tests (`InlineTest`).
-/

namespace Strata.Dyn.RegionsTest

open Strata.Dyn.Exec

/-- Two region owners over the base. -/
public environment Loops extends Base where
  namespace loops
  open base
  /-- Runs `body` on `0, …, n - 1`, in order, and returns the sum of its results. -/
  insn sumTo (n : Int) (&body (i : Int) : Int) : Int
  /-- Runs `body` on `0`, then on `1`, and returns the second result. -/
  insn twice [a] (&body (i : Int) : a) : a
  pure insn add (lhs rhs : Int) : Int
  pure insn lt (lhs rhs : Int) : Bool
  end loops

namespace Rules

@[expose] public section

variable {ε : Eff} {E : Type}

/-- The remaining `k` runs of `body` from `i`, with `acc` so far. -/
def sumFrom (body : Exec.Region ε [Int] Int) : Nat → Int → Int → Sem ε E Int
  | 0, _, acc => pure acc
  | k + 1, i, acc => do sumFrom body k (i + 1) (acc + (← runRegion body i))

@[dyn_sem Loops.sumTo] def sumTo (n : Int) (body : Exec.Region ε [Int] Int) : Sem ε E Int :=
  sumFrom body n.toNat 0 0

@[dyn_sem Loops.twice] def twice {α : Type} (body : Exec.Region ε [Int] α) : Sem ε E α := do
  discard <| runRegion body 0
  runRegion body 1

@[dyn_sem Loops.add] def add (a b : Int) : Int := a + b
@[dyn_sem Loops.lt] def lt (a b : Int) : Bool := decide (a < b)

end

end Rules

#dyn_coverage Loops (complete)

public section
#dyn_sem_table LoopsSem for Loops
end

/-! ## Running -/

/-- What a run is seen to do. -/
inductive Observation where
  | returned (value : Int)
  | fault (f : String)
  | unexpected
  deriving BEq

private def Observation.toString : Observation → String
  | .returned n => s!"returned {n}"
  | .fault f => s!"fault {f}"
  | .unexpected => "unexpected"

private instance : ToString Observation := ⟨Observation.toString⟩

private def observe (out : Outcome LoopsSem.model) : Observation :=
  match out.result with
  | .fault f => .fault (repr f).pretty
  | .ok _ =>
    match out.read? Int with
    | some n => .returned n
    | none => .unexpected

/-- Function `f` of `m`, prepared, as a runner on an integer. -/
private def runner {α : Type} (m : Module Loops.env α) (f : Name) :
    Except Fault (Int → Observation) := do
  let ⟨_, wf, index⟩ ← prepare LoopsSem.model m f
  return fun n => observe (runPrepared wf index #[LoopsSem.model.arg n Run] 10000 fun _ => 0)

private def inputs : List Int := [-1, 0, 1, 2, 3, 5]

/-! ## Kept and refused owners

Each refused for its reason, compared structurally, beside an accepted twin that retains the
owner: `sumTo`, whose region holds a `twice`, refused at `sumTo` with nothing retained and at the
`twice` inside its region with `sumTo` retained; kept, unchanged, with both retained. -/

/-- `f` sums, over `0, …, n - 1`, `twice`'s result on its region, which adds the index. -/
private def nested := "module nested {
  func @f(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      %s.0 : base.Int = loops.sumTo(%n.0) {
        body.0(%i.0 : base.Int):
          %t.0 : base.Int = loops.twice[base.Int] {
            inner.0(%j.0 : base.Int):
              %p.0 : base.Int = loops.add(%i.0, %j.0)
              ret(%p.0)
          }
          ret(%t.0)
      }
      ret(%s.0)
  }
}"

/-- The owners of `ops` retained. -/
private def keeping (ops : List Name) : Name → Bool := (ops.contains ·)

/-- Fail unless `regions` refuses `nested` under `refused` for `reason`, printing the refusal,
and keeps it, unchanged and with the same runs, under `twin`. -/
private def twins (refused twin : Name → Bool) (reason : Lower.Regions.Reason) : IO Unit := do
  let .ok m ← Module.read Loops.env nested "t.dyn" | throw (.userError "does not read")
  match regions (Lower.Stage.of m) refused with
  | .error e =>
    unless e.reason == reason do throw (.userError s!"refused for another reason: {e}")
    IO.println e
  | .ok _ => throw (.userError "not refused")
  match regions (Lower.Stage.of m) twin with
  | .ok s =>
    unless toString s.module == toString m do throw (.userError "the twin's stage is not its input")
    match runner m (.str .base "f") with
    | .ok run => IO.println s!"kept: {inputs.map fun n => toString (run n)}"
    | .error e => throw (.userError s!"{repr e}")
  | .error e => throw (.userError s!"the twin is refused: {e}")

/--
info: .f:.entry#0:0: .loops.sumTo owns regions, which the chain neither keeps nor lowers
kept: [returned 0, returned 0, returned 1, returned 3, returned 6, returned 15]
.f:.body#0:0: .loops.twice owns regions, which the chain neither keeps nor lowers
kept: [returned 0, returned 0, returned 1, returned 3, returned 6, returned 15]
-/
#guard_msgs in
#eval do
  twins (keeping []) (keeping [Loops.sumTo.name, Loops.twice.name]) (.unretained Loops.sumTo.name)
  twins (keeping [Loops.sumTo.name]) (keeping [Loops.sumTo.name, Loops.twice.name])
    (.unretained Loops.twice.name)

/-- An environment with a terminal operation that owns regions. -/
private environment Term extends Base where
  namespace t
  open base
  pure terminal insn run (&body : Bool) (^k (b : Bool))
  end t

/-- `run` ending a block with its region, or a jump in its place. -/
private def terminal (owns : Bool) : String := s!"module m \{
  func @f() -> base.Bool \{
    entry.0():
      {if owns then "t.run ^k.0() {
        body.0():
          ret(true)
      }" else "jump ^k.0(true)"}
    k.0(%b.0 : base.Bool):
      ret(%b.0)
  }
}"

/-- info: .f:.entry#0:0: .t.run is a terminal operation with regions, which the chain does not keep -/
#guard_msgs in
#eval show IO Unit from do
  let read (text : String) := do
    let .ok m ← Module.read Term.env text "t.dyn" | throw (IO.userError "does not read")
    return regions (Lower.Stage.of m) (fun _ => true)
  match ← read (terminal true) with
  | .error e =>
    unless e.reason matches .terminal _ do throw (.userError s!"{e}")
    IO.println e
  | .ok _ => throw (.userError "not refused")
  unless (← read (terminal false)) matches .ok _ do throw (.userError "the twin is refused")

end Strata.Dyn.RegionsTest
