/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
How the analysis's time grows with the number of raise sites. These checks time compiled code,
so they live in this executable rather than in a module's `#eval`, which the interpreter runs.
-/
module

public import StrataPython.Admission.PyLateV0.Analyzer

@[expose] public section

namespace StrataPython.Admission.PyLateV0.Tests.Growth

open StrataPython.Admission.PyLateV0

def ensure (condition : Bool) (message : String) : IO Unit :=
  if condition then pure () else throw (IO.userError message)

/-- The time of `work k` for each `k` below `count`, in nanoseconds. `work` returns a number that
the loop adds up, and the loop's result decides an action before the clock is read again, so that
every call runs between the two readings. -/
def timeLoop (count : Nat) (work : Nat → Nat) : IO Nat := do
  let start ← IO.monoNanosNow
  -- The sum starts from the clock's reading, so that no call runs before it.
  let mut total := start % 2
  for k in [0:count] do
    total := total + work k
  if total == 0 then IO.print ""
  let stop ← IO.monoNanosNow
  return stop - start

/-- The least time of three runs of `work n` for each of `small` and `large`, run in turn, less the
least time of three runs of `base n`, over `units n`, in nanoseconds; an error when a difference
isn't positive, e.g. when the clock didn't move. -/
def perUnit (name : String) (small large : Nat) (work base : Nat → IO Nat) (units : Nat → Nat) :
    IO (Int × Int) := do
  let mut least : Array Nat := #[0, 0, 0, 0]
  for round in [0:3] do
    let mut j := 0
    for n in [small, large] do
      for (i, run) in [(j, work n), (j + 1, base n)] do
        let time ← run
        least := least.set! i (if round == 0 then time else min time least[i]!)
      j := j + 2
  let per (i : Nat) (n : Nat) : IO Int := do
    let time : Int := (least[i]! : Int) - (least[i + 1]! : Int)
    if time ≤ 0 then
      throw (IO.userError s!"{name}: at {n}, the work took {time} ns more than its base")
    return time / (units n : Int)
  return (← per 0 small, ← per 2 large)

/-- Joining a flow of `n` raised cases of one class, each from a raise site of its own, with a flow
of three more cases (`RaisedFlow.join`) takes time that grows linearly with `n`: its time per case
of the first flow grows at most twice from 500 to 4000 cases. A push of a case's position that
copies the positions of its class makes it grow with `n`. The test's base builds the second flow
without the join. -/
def testRaisedJoinGrowth : IO Unit := do
  let case (k : Nat) : RaisedCase :=
    { cls := "KeyError", value := V [.tint], state := AState.empty,
      origin := ⟨NodeId.root.child k, k, 0⟩ }
  let right (n k : Nat) : RaisedFlow :=
    { cases := [case (n + 3 * k), case (n + 3 * k + 1), case (n + 3 * k + 2)] }
  let left (n : Nat) : RaisedFlow := { cases := (List.range n).map case }
  -- About 2,000,000 cases of the first flow at each size.
  let count (n : Nat) := 2000000 / n
  let (small, large) ← perUnit "raised join" 500 4000
    (fun n => let flow := left n
      timeLoop (count n) fun k => (RaisedFlow.join flow (right n k)).cases.length)
    (fun n => let flow := left n
      timeLoop (count n) fun k => (right n k).cases.length + flow.cases.length % 2)
    (fun n => count n * n)
  IO.println s!"raised join: {small} ns per case of 500, {large} for 4000"
  ensure (large ≤ 2 * small)
    s!"a raised join takes {large} ns per case of 4000, more than twice {small} for 500"

/-- A machine raise at a new site (`mraise`) takes time that doesn't grow with the raise log of the
run: its time per raise grows at most twice from a log of 500 rows to one of 4000. A context that
the raise still holds while it updates the log makes the update copy the log, and the time per
raise grows with the log. Each run makes a quarter as many raises as the log has rows, on the same
log; the test's base makes no raise. -/
def testRaiseLogGrowth : IO Unit := do
  let site (k : Nat) : Pos := ⟨NodeId.root.child k, k, 0⟩
  let raises (first count : Nat) : M Unit :=
    (List.range count).forM fun k => discard (mraise (site (first + k)) {} AState.empty ["KeyError"])
  let logOf (rows : Nat) : Actx := ((raises 0 rows).run { policy := Policy.audit }).2
  -- About 300,000 raises at each size.
  let count (rows : Nat) := 1200000 / rows
  let (small, large) ← perUnit "raise log" 500 4000
    (fun rows => let log := logOf rows
      timeLoop (count rows) fun k =>
        ((raises (rows + k % 2) (rows / 4)).run log).2.machineRaiseList.size)
    (fun rows => let log := logOf rows
      timeLoop (count rows) fun k => ((raises (rows + k % 2) 0).run log).2.machineRaiseList.size)
    (fun rows => count rows * (rows / 4))
  IO.println s!"raise log: {small} ns per raise after 500 rows, {large} after 4000"
  ensure (large ≤ 2 * small)
    s!"a machine raise takes {large} ns after a log of 4000 rows, more than twice {small} after 500"

/-- The module `d = {"a": seed + 1}`, `k = "A".lower()` and `n` lines `y = d[k] + d[k] + d[k]`, each
node at a position of its own. -/
def subscripts (n seed : Nat) : Program :=
  let at_ (k : Nat) : Pos := ⟨NodeId.root.child k, k / 16 + 1, k % 16⟩
  let name (k : Nat) (x : String) : Expr := .name (at_ k) x
  let item (line j : Nat) : Expr :=
    let k := 16 * line + 3 * j
    .subscr (at_ k) (name (k + 1) "d") (name (k + 2) "k")
  let line (i : Nat) : ModItem :=
    let k := 16 * (i + 2)
    .stmt (.assign (at_ (k + 13)) (.tname (at_ (k + 14)) "y")
      (.binop (at_ (k + 15)) .add (.binop (at_ (k + 12)) .add (item (i + 2) 0) (item (i + 2) 1))
        (item (i + 2) 2)))
  { items :=
      .stmt (.assign (at_ 1) (.tname (at_ 2) "d")
        (.dictlit (at_ 3) [(.const (at_ 4) (.cstr "a"), .const (at_ 5) (.cint (seed + 1)))])) ::
      .stmt (.assign (at_ 17) (.tname (at_ 18) "k")
        (.call (at_ 19) (.attr (at_ 20) (.const (at_ 21) (.cstr "A")) "lower") [] [])) ::
      (List.range n).map line }

/-- The module `class C:` with `def __len__(self): return 1`, `x = C()` and `n` truth tests
`if x: y = seed`, each at a position of its own. -/
def truthTests (n seed : Nat) : Program :=
  let at_ (k : Nat) : Pos := ⟨NodeId.root.child k, k / 16 + 1, k % 16⟩
  let lengthMethod : FuncDef :=
    { p := at_ 2, name := "__len__", params := [{ name := "self" }],
      body := [.ret (at_ 3) (some (.const (at_ 4) (.cint 1)))] }
  let test (i : Nat) : ModItem :=
    let k := 16 * (i + 2)
    .stmt (.ifS (at_ k) (.name (at_ (k + 1)) "x")
      [.assign (at_ (k + 2)) (.tname (at_ (k + 3)) "y") (.const (at_ (k + 4)) (.cint seed))] [])
  { items :=
      .cdef { p := at_ 1, name := "C", bases := [], fields := [], methods := [lengthMethod] } ::
      .stmt (.assign (at_ 17) (.tname (at_ 18) "x") (.call (at_ 19) (.name (at_ 20) "C") [] [])) ::
      (List.range n).map test }

/-- The charged steps of the analysis of `program` under the default policy, which aborts at a
`KeyError`: a site then adds no case to the raised flow, only its records. -/
def stepsOf (program : Program) : Nat :=
  ((RuleDriven.runProgramDefault program).run { keepStates := false }).2.steps

/-- The analysis of a module of `n` statements that each record something of their own takes time
that grows linearly with `n`, under the default policy, which aborts the raises of a `KeyError`, so
that no raised flow grows with the module: its time per charged step grows at most three times from
`n` to `8 * n` statements. The modules are `n` lines `y = d[k] + d[k] + d[k]`, each with three raise
sites, from 500 lines, and `n` truth tests `if x:` on an object whose class defines `__len__`, each
of which files an obligation, from 1000 tests. The records of each site, e.g. its residual and its
obligation, are updated in place. A function that holds the context while it updates it copies the
records of the whole run, and the time per charged step grows with `n`. Each run of the smaller
module is repeated to take about 100 ms; the test's base is the module without the statements. -/
def testRaiseSitesGrowth : IO Unit := do
  for (name, program, small) in
      [("raise sites", subscripts, 500), ("truth tests", truthTests, 1000)] do
    let large := 8 * small
    let base := stepsOf (program 0 0)
    -- Runs of the smaller module that take about 100 ms together, and as many of the larger
    -- module's statements.
    let once ← timeLoop 1 fun seed => stepsOf (program small seed)
    let repeats := max 1 (100000000 / max once 1)
    let count (n : Nat) := max 1 (repeats * small / n)
    let (perSmall, perLarge) ← perUnit name small large
      (fun n => timeLoop (count n) fun seed => stepsOf (program n seed))
      (fun n => timeLoop (count n) fun seed => stepsOf (program 0 seed))
      (fun n => count n * (stepsOf (program n 0) - base))
    IO.println
      s!"{name}: {perSmall} ns per charged step for {small} statements, {perLarge} for {large}"
    ensure (perLarge ≤ 3 * perSmall)
      s!"{name}: {perLarge} ns per charged step for {large} statements, more than three times {perSmall} for {small}"

def runAll : IO Unit := do
  testRaiseSitesGrowth
  testRaisedJoinGrowth
  testRaiseLogGrowth
  IO.println "Growth tests passed"

end StrataPython.Admission.PyLateV0.Tests.Growth
