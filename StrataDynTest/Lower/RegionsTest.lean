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

/-! ## An owner the table lowers itself, in a loop invariant or around one

The table reads such an owner's regions itself, so the chain checks them before it asks for the
fragment: a `base.old` in them, in a loop invariant's region, is refused as one the invariant
applies directly is, and a loop invariant in them is refused, which the table's fragment would not
keep as the source's.  The tables here lower `attempting.attempt` and `loops.twice` to `0`,
reading none of their regions. -/

/-- `owner`'s region counts from its index to `2`, its head stating an invariant of the source's,
`true`, whose operations the target has. -/
private def countIn (owner : String) : String := s!"module count_in \{
  func @f(%n.0 : base.Int) -> base.Int \{
    entry.0(%n.0 : base.Int):
      %s.0 : base.Int = {owner} \{
        body.0(%i.0 : base.Int):
          jump ^head.0(%i.0)
        head.0(%j.0 : base.Int):
          %inv.0 : base.Unit = base.loopInvariant \{
            inv.0():
              %ok.0 : base.Bool = const true
              ret(%ok.0)
          }
          %two.0 : base.Int = const 2
          %more.0 : base.Bool = loops.lt(%j.0, %two.0)
          branch(%more.0) ^step.0() ^out.0()
        step.0():
          %one.0 : base.Int = const 1
          %k.0 : base.Int = loops.add(%j.0, %one.0)
          jump ^head.0(%k.0)
        out.0():
          ret(%j.0)
      }
      ret(%s.0)
  }
}"

/-- A read-only owner that passes its region's failure on, as one in a loop invariant must. -/
public environment Attempting extends Base where
  namespace attempting
  open base
  /-- Runs `body`, and returns its value, or transfers to `err` with its error. -/
  pure insn attempt [a] (&body : Except Int a) (^err (e : Int)) : a
  end attempting

section
open Lower Emit

/-- `attempting.attempt`'s fragment: `0`, whatever its region. -/
private def attemptZero {α : Type} :
    Except Fragment.Error (Fragment.ShapedAt LowerTest.CoreToy.env (Option α)) :=
  Fragment.buildAt none [] [[Base.Int], [Base.Int]] fun ok _ => do
    let zero ← int (.str .base "zero") 0
    Base.jump (ok.bind zero)

/-- `attempting.attempt`'s fragment of one operand, which it delivers, whatever its region. -/
private def attemptFirst {α : Type} :
    Except Fragment.Error (Fragment.ShapedAt LowerTest.CoreToy.env (Option α)) :=
  Fragment.buildAt none [Base.Int] [[Base.Int], [Base.Int]] fun v ok _ => Base.jump (ok.bind v)

/-- `attempting.attempt`'s fragment of one operand of type `t`, which it ignores: `0`, whatever
its region. -/
private def attemptIgnoring {α : Type} (t : TypeExpr LowerTest.CoreToy.env) :
    Except Fragment.Error (Fragment.ShapedAt LowerTest.CoreToy.env (Option α)) :=
  Fragment.buildAt none [t] [[Base.Int], [Base.Int]] fun _ ok _ => do
    let zero ← int (.str .base "zero") 0
    Base.jump (ok.bind zero)

/-- `loops.twice`'s fragment: `0`, whatever its region. -/
private def twiceZero {α : Type} :
    Except Fragment.Error (Fragment.ShapedAt LowerTest.CoreToy.env (Option α)) :=
  Fragment.buildAt none [] [[Base.Int]] fun ok => do
    let zero ← int (.str .base "zero") 0
    Base.jump (ok.bind zero)

end

/-- A loop whose head's invariant applies `attempting.attempt`, its region returning `n` at the
call if `old`, else as it is. -/
private def attemptInInvariant (old : Bool) : String := s!"module attempt_in_invariant \{
  func @f(%n.0 : base.Int, %b.0 : base.Bool) -> base.Int \{
    entry.0(%n.0 : base.Int, %b.0 : base.Bool):
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant \{
        inv.0():
          %t.0 : base.Int = attempting.attempt[base.Int] ^fail.1() \{
            body.0():
{if old then "              %o.0 : base.Int = base.old[base.Int, base.Int] ^fail.0() {
                old.0():
                  %w.0 : base.Except(base.Int, base.Int) = base.ok[base.Int, base.Int](%n.0)
                  ret(%w.0)
              }
              %r.0 : base.Except(base.Int, base.Int) = base.ok[base.Int, base.Int](%o.0)
              ret(%r.0)
            fail.0(%e.0 : base.Int):
              %f.0 : base.Except(base.Int, base.Int) = base.error[base.Int, base.Int](%e.0)
              ret(%f.0)
" else "              %r.0 : base.Except(base.Int, base.Int) = base.ok[base.Int, base.Int](%n.0)
              ret(%r.0)
"}          }
          %ok.0 : base.Bool = const true
          ret(%ok.0)
        fail.1(%e.1 : base.Int):
          ret(false)
      }
      branch(%b.0) ^head.0() ^out.0()
    out.0():
      ret(%n.0)
  }
}"

/-- The source's invariants in the catalog of `text`'s program through the chain, `tbl` its table,
or the refusal. -/
private def sourceIn {src : Env Unit} [base ≼ src] [Core.Target LowerTest.CoreToy.env]
    (text : String) (tbl : Lower.Table src LowerTest.CoreToy.env) : IO String := do
  match ← Module.read src text "t.dyn" with
  | .error e => return toString e
  | .ok m =>
    return match Lower.Pipeline.toCore tbl m with
      | .error e => toString e
      | .ok (_, c) => toString ((c.invariants.filter (·.supplier == .source)).map (·.label))

/--
info: an invariant's owner, its region reading n at the call: .f:.inv#0:0: lower: a loop invariant applies base.old, the state at the function's call
an invariant's owner, its region reading n: #[.f!property.inv#0]
an owner around an invariant: .f:.entry#0:0: lower: a region of .loops.twice, which the table lowers itself, holds a loop invariant
-/
#guard_msgs in
#eval show IO Unit from do
  let attempting : Lower.Table Attempting.env LowerTest.CoreToy.env :=
    { Lower.Table.ofPolicy Attempting.env LowerTest.CoreToy.env with
      region := fun name => if name == Attempting.attempt.name then
        some ⟨fun _ i => (⟨·, i.args⟩) <$> attemptZero⟩ else none }
  let loops : Lower.Table Loops.env LowerTest.CoreToy.env :=
    { Lower.Table.ofPolicy Loops.env LowerTest.CoreToy.env with
      region := fun name => if name == Loops.twice.name then
        some ⟨fun _ i => (⟨·, i.args⟩) <$> twiceZero⟩ else none }
  IO.println s!"an invariant's owner, its region reading n at the call: \
    {← sourceIn (attemptInInvariant true) attempting}"
  IO.println s!"an invariant's owner, its region reading n: \
    {← sourceIn (attemptInInvariant false) attempting}"
  IO.println s!"an owner around an invariant: {← sourceIn (countIn "loops.twice[base.Int]") loops}"

/-! An owner's fragment takes the owner's operands, then values in scope at it: `attemptFirst`
given `%n.0`, a parameter, converts; given `%t.0`, the owner's own result, it is refused. -/

private def attemptReading := "module attempt_reading {
  func @f(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      %t.0 : base.Int = attempting.attempt[base.Int] ^fail.0() {
        body.0():
          %r.0 : base.Except(base.Int, base.Int) = base.ok[base.Int, base.Int](%n.0)
          ret(%r.0)
      }
      ret(%t.0)
    fail.0(%e.0 : base.Int):
      ret(%e.0)
  }
}"

/--
info: n: converted
t: refused
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept ((← Module.read Attempting.env attemptReading "t.dyn").mapError toString)
  for (name, v) in [("n", 0), ("t", 1)] do
    let tbl : Lower.Table Attempting.env LowerTest.CoreToy.env :=
      { Lower.Table.ofPolicy Attempting.env LowerTest.CoreToy.env with
        region := fun n => if n == Attempting.attempt.name then
          some ⟨fun _ _ => (⟨·, #[⟨v⟩]⟩) <$> attemptFirst⟩ else none }
    match Lower.Pipeline.toCore tbl m with
    | .error (.chain { reason := .lower (.ownerOperands op), .. }) =>
      unless op == Attempting.attempt.name do throw (.userError s!"another owner: {op.escaped}")
      IO.println s!"{name}: refused"
    | .error e => IO.println s!"{name}: refused for another reason: {e}"
    | .ok _ => IO.println s!"{name}: converted"

/-! A value in scope the owner's fragment takes, it takes at the value's type: placing binds a
formal to its value by name, which erases the formal's type.  `attemptIgnoring` given `%n.0`, a
`base.Int` it does not read, converts with its formal a `base.Int`, and is refused with its formal
a `base.Bool`, which the check of the output would not see. -/

/--
info: base.Int: converted
base.Bool: .f:.entry#0:0: lower: the fragment of .attempting.attempt, which the table lowers itself, takes its operand 0 at type .base.Bool, its value one of type .base.Int
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept ((← Module.read Attempting.env attemptReading "t.dyn").mapError toString)
  let types : List (String × TypeExpr LowerTest.CoreToy.env) :=
    [("base.Int", Base.Int), ("base.Bool", Base.Bool)]
  for (name, t) in types do
    let tbl : Lower.Table Attempting.env LowerTest.CoreToy.env :=
      { Lower.Table.ofPolicy Attempting.env LowerTest.CoreToy.env with
        region := fun n => if n == Attempting.attempt.name then
          some ⟨fun _ _ => (⟨·, #[⟨0⟩]⟩) <$> attemptIgnoring t⟩ else none }
    match Lower.Pipeline.toCore tbl m with
    | .error e => IO.println s!"{name}: {e}"
    | .ok _ => IO.println s!"{name}: converted"

/-! Inside a `base.old` region, which reads the state at the call, only the parameters are in
scope besides the region's own values: `attemptFirst` given `%n.0`, a parameter, converts; given
`%r.0`, the clause's result, a value of the state now, it is refused. -/

private def attemptInOld := "module attempt_in_old {
  extern func @f(%n.0 : base.Int) -> base.Int
    free ensures {
      post.0(%r.0 : base.Int):
        %o.0 : base.Int = base.old[base.Int, base.Int] ^fail.0() {
          old.0():
            %t.0 : base.Int = attempting.attempt[base.Int] ^fail.1() {
              body.0():
                %x.0 : base.Except(base.Int, base.Int) = base.ok[base.Int, base.Int](%n.0)
                ret(%x.0)
            }
            %e.0 : base.Except(base.Int, base.Int) = base.ok[base.Int, base.Int](%t.0)
            ret(%e.0)
          fail.1(%exc.1 : base.Int):
            %f.0 : base.Except(base.Int, base.Int) = base.error[base.Int, base.Int](%exc.1)
            ret(%f.0)
        }
        %b.0 : base.Bool = const true
        ret(%b.0)
      fail.0(%exc.0 : base.Int):
        unreachable
    }
}"

/--
info: n: converted
r: refused
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept ((← Module.read Attempting.env attemptInOld "t.dyn").mapError toString)
  for (name, v) in [("n", 0), ("r", 1)] do
    let tbl : Lower.Table Attempting.env LowerTest.CoreToy.env :=
      { Lower.Table.ofPolicy Attempting.env LowerTest.CoreToy.env with
        region := fun n => if n == Attempting.attempt.name then
          some ⟨fun _ _ => (⟨·, #[⟨v⟩]⟩) <$> attemptFirst⟩ else none }
    match Lower.Pipeline.toCore tbl m with
    | .error (.chain { reason := .lower (.ownerOperands op), .. }) =>
      unless op == Attempting.attempt.name do throw (.userError s!"another owner: {op.escaped}")
      IO.println s!"{name}: refused"
    | .error e => IO.println s!"{name}: refused for another reason: {e}"
    | .ok _ => IO.println s!"{name}: converted"

end Strata.Dyn.RegionsTest
