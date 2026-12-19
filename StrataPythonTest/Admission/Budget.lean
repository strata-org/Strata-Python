/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import StrataPython.Admission.PyLateV0.Analyzer
public meta import StrataPython.Admission.PyLateV0.Syntax.Check
public meta import StrataPython.Admission.PyLateV0.Syntax.Label
public meta import StrataPythonTest.Util.Python
public meta import StrataPythonTest.Admission.TimeUtil

/-! # How PyLate v0's work per charged step grows

The checks of `StrataPythonTestExtra/AdmissionBudgetTest.lean`. The admission pass's copy of
PyLate v0 stops when it has spent a budget of charged steps (`PyLateV0.defaultBudget`). A step costs
more on a larger state (`stepCost`), but the budget bounds the number of charged steps, not the
time: a step doesn't count every cost of its work, e.g. the size of the values that it works on.

The heartbeat check (`checkHeartbeats`) runs in Lean's interpreter, from the test file's `#eval`.
It runs PyLate v0 as the admission pass does on generated programs of two sizes, `n` and `4 * n`,
and checks that the heartbeats (`IO.getNumHeartbeats`, which count the runtime's small allocations)
per charged step on the larger one are at most twice those on the smaller one. Each program runs
once on its smaller size, whose heartbeats also count allocations that happen only once in a
process, and then once on each size. The interpreter allocates at almost every step, so its
heartbeats grow with the work, also with work that allocates nothing in compiled code. The
programs are one function that binds `n` names to dict displays, to dict comprehensions or to ints,
a function that calls `n` helper functions, the first `n` units of the corpus program `comp.py` with
their calls, 10 reads of a literal key from a dict that may be any of `n` dicts, which check the
keys of all `n` dicts once per read, and 20 calls of an opaque builtin, which may raise any of the
program's `n` exception classes. Each run must end within the budget, so that its steps count the
whole run.

The other checks (`runAll`) run compiled, through the executable `admissionTests budget`
(`Scripts/admissionTests.lean`). A step on a value that may be one of `n` objects, e.g. a pop from a
value that may be any of `n` dicts, or an attribute read on an instance of any of `n` classes, does
its work once per object or class, and each time it may scan the whole state, e.g. for the
iterators that a change of the dict's keys affects, so the step's work grows with `n` times the
state. Those scans allocate nothing, so the heartbeats don't see them; the budget charges each pass
beyond the first (`spendPasses`). So the test also runs, for each kind of such step, a program that
makes 200 objects (80 for a comparison, which works on each pair of the classes), each with at
least `cells` cells or names, and one more, takes the step once on the one more, so that what the
step does once in a run is done, and then once through a name that may be any of the others. The
step must charge at least `(n - 1) * (cells * n / 64)` steps. With a budget that pays for the
program before it and for 300 steps more, which covers the step's own steps but not its passes, the
run must spend the budget after it has charged more than the program before the step, and the
unpaid step must take less than 99% of the heartbeats that it takes when its passes are paid, and
less than half where the passes allocate more than the rest of the step: it skips them. A step that
doesn't skip them takes as many heartbeats as the paid one, give or take a few hundred.

Two steps go over the state once, whatever `n` is: a read of a keys view of a dict that may be any
of `n` dicts, and the check of a `tuple[int, int]` annotation on a value that may be any of `n`
tuples. Their time per charged step must grow at most twice when `n` grows 16 times, from 50 to 800:
the least time of five runs of the program with 20 or 100 such steps, less the least time of five
runs of the program without them, over the steps that they charge. The time is the CPU time of the
thread (`cpuNanos`), each run makes enough calls of PyLate v0's run that the difference takes at
least 200 ms, and the four programs alternate, so that a slow phase of the machine slows all four.
A pass over the state for each object makes the time per step grow about 4.2 times for the view
and 23 times for the annotation. A call of an opaque builtin and a sort with a key, each of which
may raise any of the program's 640 exception classes, must also charge one step more per 64 of the
classes, and, after 64 more names, at least one step for each class beyond the first, which pays for
a pass over the state.
-/

namespace StrataPython.AdmissionBudgetTest

open StrataPython (withPython)
open StrataPython.AdmissionTimeUtil

/-- A generated program, by its size. -/
private structure BudgetProgram where
  name : String
  n : Nat
  source : Nat → String

/-- One function that binds `n` names, each to `value i`. -/
private meta def bindings (value : Nat → String) (n : Nat) : String :=
  "def main() -> int:\n    r = 0\n" ++
    String.join ((List.range n).map fun i => s!"    x{i} = {value i}\n") ++ "    return r\n"

/-- `n` helper functions, each with a dict and a list, and one function that calls each once. -/
private meta def helperCalls (n : Nat) : String :=
  String.join ((List.range n).map fun i =>
    s!"def g{i}(a):\n" ++ "    d = {\"a\": True}\n    e = [a]\n    return 0\n") ++
  "def main() -> int:\n    r = 0\n" ++
    String.join ((List.range n).map fun i => s!"    r = r + g{i}(1)\n") ++ "    return r\n"

/-- The lines before the first unit of `comp.py`, its first `k` units, each a function `U…` with
its body, and the first `k` of its `try` blocks, each of which calls one unit. -/
private meta def compCut (text : String) (k : Nat) : String :=
  let lines := text.splitOn "\n"
  let firstUnit := lines.findIdx (·.startsWith "def U")
  let firstTry := lines.findIdx (· == "try:")
  -- Groups of lines, each from a line that `starts` to the line before the next such line.
  let groups (starts : String → Bool) (ls : List String) : Array (List String) :=
    ls.foldl (fun (acc : Array (List String)) l =>
      if starts l || acc.isEmpty then acc.push [l] else acc.modify (acc.size - 1) (· ++ [l])) #[]
  let units := groups (·.startsWith "def U") ((lines.drop firstUnit).take (firstTry - firstUnit))
  let tries := groups (· == "try:") (lines.drop firstTry)
  "\n".intercalate (lines.take firstUnit ++ (units.toList.take k).flatten ++
    (tries.toList.take k).flatten) ++ "\n"

private meta def compFile : System.FilePath :=
  "StrataPython" / "Admission" / "PyLateV0" / "corpus" / "generated" / "comp.py"

/-- `n` objects of one kind and one more, a name `v` that may be any of the `n`, a name `w` that is
the one more, the statements `prelude`, and `m` statements `op`; for `"exception"`, only `n`
exception classes, the statements `prelude` and the `m` statements. The kinds: `"dict"`, one-key dicts;
`"tuple"`, tuples of two ints; `"set"`, one-int sets; `"list"`, one-int lists; `"object"`, objects
of a class with one field; `"class"`, instances of classes of their own, each with one field and a
method `m`; `"exception"`, exception classes. -/
private meta def fanout (kind prelude op : String) (m n : Nat) : String :=
  let item (i : Nat) : String := match kind with
    | "tuple" => s!"({i}, {i})"
    | "set" => "{" ++ toString i ++ "}"
    | "list" => s!"[{i}]"
    | "object" => s!"C({i})"
    | "class" => s!"C{i}()"
    | _ => "{\"k" ++ toString i ++ "\": " ++ toString i ++ "}"
  let cls := match kind with
    | "object" => "class C:\n    def __init__(self, a):\n        self.a = a\n\n"
    | "class" => String.join ((List.range (n + 1)).map fun i =>
        s!"class C{i}:\n    def __init__(self):\n        self.a = 0\n\n    def m(self):\n        return 0\n\n")
    | _ => ""
  let objects := if kind == "exception" then
      String.join ((List.range n).map fun i => s!"class X{i}(Exception):\n    pass\n\n")
    else cls ++ "vs = [" ++ ", ".intercalate ((List.range n).map item) ++
      "]\nn = len(\"ab\")\nv = vs[n]\n" ++ s!"w = {item n}\n"
  objects ++ (if prelude.isEmpty then "" else prelude ++ "\n") ++
    String.join ((List.range m).map fun _ => op ++ "\n")

/-- The steps on a value that may be one of `n` objects, one for each kind of site that charges for
its passes: their name, the kind of objects (`fanout`), the fewest cells of each object, whether
their passes allocate more than the rest of the step, so that the heartbeats show that an unpaid
step skips them, and the step on a given name. -/
private meta def fanoutSteps : List (String × String × Nat × Bool × (String → String)) := [
  ("get", "dict", 2, true, fun x => s!"y = {x}.get(\"A\".lower())"),
  ("pop", "dict", 2, true, fun x => s!"{x}.pop(\"A\".lower(), None)"),
  ("setdefault", "dict", 2, true, fun x => s!"y = {x}.setdefault(\"A\".lower(), 1)"),
  ("items", "dict", 2, true, fun x => s!"y = {x}.items()"),
  ("copy", "dict", 2, true, fun x => s!"y = {x}.copy()"),
  ("clear", "dict", 2, true, fun x => s!"{x}.clear()"),
  ("popitem", "dict", 2, true, fun x => s!"{x}.popitem()"),
  ("store", "dict", 2, false, fun x => s!"{x}[\"A\".lower()] = 1"),
  ("update", "dict", 2, true, fun x => s!"{x}.update(\{\"A\".lower(): 1})"),
  ("attribute_read", "object", 1, true, fun x => s!"y = {x}.a"),
  ("attribute_write", "object", 1, true, fun x => s!"{x}.a = 2"),
  ("method_read", "class", 1, true, fun x => s!"y = {x}.m"),
  ("attribute_write_on_classes", "class", 1, true, fun x => s!"{x}.a = 2"),
  ("truth_on_classes", "class", 1, true, fun x => s!"if {x}:\n    pass"),
  ("item_read", "tuple", 2, true, fun x => s!"y = {x}[0]"),
  ("dict_item_read", "dict", 2, true, fun x => s!"y = {x}[\"k1\"]"),
  ("pairs", "tuple", 2, true, fun x => s!"y = dict([{x}])"),
  ("hashed_key", "tuple", 2, true, fun x => s!"y = \{(1, 1): 2}.get({x})"),
  ("set_add", "set", 1, false, fun x => s!"{x}.add(\"A\".lower())"),
  ("extend_that_raises", "list", 1, false, fun x => s!"{x}.extend(1 // k for k in [0])")]

/-- The steps on a value that may be one of `n` objects, by their own `n` (`fanoutSteps`): a
comparison of an instance of any of 80 classes with itself, which does its work for each of the
6400 pairs of classes. -/
private meta def fanoutStepsAt : List (String × String × Nat × Bool × Nat × (String → String)) := [
  ("equality_on_classes", "class", 1, true, 80, fun x => s!"y = {x} == {x}")]

/-- The steps whose work over `n` objects is one pass over the state: their name, the kind of
objects (`fanout`), the statements before them, the step, and how many of them a run takes. -/
private meta def onePassSteps : List (String × String × String × String × Nat) := [
  ("keys_view", "dict", "k = v.keys()", "y = list(k)", 20),
  ("tuple_annotation", "tuple", "def f(u: tuple[int, int]) -> int:\n    return 0", "y = f(v)", 100)]

/-- The programs, given the text of `comp.py`. -/
private meta def programs (comp : String) : List BudgetProgram := [
  { name := "dict_displays", n := 50, source := bindings fun _ => "{\"a\": True}" },
  { name := "dict_comprehensions", n := 25, source := bindings fun _ => "{k: True for k in [\"a\"]}" },
  { name := "ints", n := 200, source := bindings fun i => s!"{i}" },
  { name := "helper_calls", n := 50, source := helperCalls },
  { name := "comp_units", n := 20, source := compCut comp },
  { name := "dict_item_reads", n := 25, source := fanout "dict" "" "y = v[\"k1\"]" 10 },
  { name := "opaque_calls", n := 200, source := fanout "exception" "" "y = dict.fromkeys([1])" 20 }]


/-- The ways to call an opaque function on a value that may raise any of the program's exception
classes: their name, the statements before the call, and the call. -/
private meta def opaqueSteps : List (String × String × String) :=
  [("opaque_call", "", "y = dict.fromkeys([1])"),
   ("sort_key", "xs = [1]\ndef f(x):\n    return x", "xs.sort(key=f)")]

/-- PyLate v0's run of `program`, as the admission pass runs it but with `budget`: its charged
steps, and whether it spent the budget. -/
private meta def analyse (budget : Nat) (program : Admission.PyLateV0.Program) : Nat × Bool :=
  let (_, ctx) := (Admission.PyLateV0.RuleDriven.runProgramDefault program).run
    { policy := Admission.PyLateV0.Policy.audit, budget, keepStates := false }
  (ctx.steps, ctx.budgetSpent)

/-- PyLate v0's reading of the module `source`, parsed by CPython in `dir`; `none` if PyLate v0's
reader refuses the module. -/
private meta def lower (pythonCmd dir : System.FilePath) (source : String) :
    IO (Option Admission.PyLateV0.Program) := do
  let stmts ← parseSource pythonCmd dir "m" source
  let src := Admission.PyLateV0.Label.Src.of source
  match Admission.PyLateV0.lowerModule (Admission.PyLateV0.Label.relabel src stmts) with
  | .err _ => return none
  | .ok program => return some program

/-- One run of PyLate v0: its charged steps, whether it spent the budget, and the heartbeats that it
took. -/
private structure Run where
  steps : Nat
  spent : Bool
  beats : Nat

/-- PyLate v0's run on `program`, as the admission pass runs it but with `budget`. -/
private meta def runOnce (program : Admission.PyLateV0.Program)
    (budget : Nat := Admission.PyLateV0.defaultBudget) : IO Run := do
  let start ← IO.monoNanosNow
  let beats ← IO.getNumHeartbeats
  -- The run reads `start` and `beats`, so that it can't start before both are read: `start` is
  -- never 0, and a fresh thread's first heartbeat count can be 0.
  let (steps, spent) := analyse budget (if start + beats == 0 then default else program)
  -- Print whether it spent the budget before the heartbeats are counted again, so that the run is
  -- computed in between.
  IO.print (if spent then "x" else ".")
  let beats' ← IO.getNumHeartbeats
  return { steps, spent, beats := beats' - beats }

/-- PyLate v0's run on the module `source`, parsed by CPython in `dir`, as the admission pass runs
it but with `budget`; `none` if PyLate v0's reader refuses the module. -/
private meta def measure (pythonCmd dir : System.FilePath) (source : String)
    (budget : Nat := Admission.PyLateV0.defaultBudget) : IO (Option Run) := do
  match ← lower pythonCmd dir source with
  | some program => return some (← runOnce program budget)
  | none => return none

/-- The heartbeat check of `programs`; it throws if a program's heartbeats per charged step grow
more than twice, or if a run spends the budget. -/
public meta def checkHeartbeats : IO Unit := withPython fun pythonCmd => IO.FS.withTempDir fun tmp => do
  let comp ← IO.FS.readFile compFile
  let mut failures : Array String := #[]
  for prog in programs comp do
    match ← lower pythonCmd (tmp / s!"{prog.name}-{prog.n}") (prog.source prog.n),
        ← lower pythonCmd (tmp / s!"{prog.name}-{4 * prog.n}") (prog.source (4 * prog.n)) with
    | some small, some large =>
      let _ ← runOnce small
      let r₁ ← runOnce small
      let r₂ ← runOnce large
      let per₁ := r₁.beats / max 1 r₁.steps
      let per₂ := r₂.beats / max 1 r₂.steps
      IO.println s!"\n{prog.name}: {per₁} heartbeats per charged step for {prog.n} ({r₁.steps} steps), {per₂} for {4 * prog.n} ({r₂.steps} steps)"
      if r₁.spent || r₂.spent then failures := failures.push s!"{prog.name}: the run spent the budget"
      else if per₂ > 2 * per₁ then
        failures := failures.push s!"{prog.name}: {per₂} heartbeats per charged step for {4 * prog.n}, more than twice {per₁} for {prog.n}"
    | _, _ => failures := failures.push s!"{prog.name}: PyLate v0's reader refuses it"
  if !failures.isEmpty then
    throw <| .userError s!"AdmissionBudgetTest: {", ".intercalate failures.toList}"
  IO.println s!"AdmissionBudgetTest: the heartbeats per charged step of each of the {(programs comp).length} programs grow at most twice when the program grows four times"

/-- The programs for the time per charged step of some steps on a value that may be any of `n`
objects (`fanout`): the program without the steps and the one with them, the charged steps of
each, and the number of calls of PyLate v0's run that each timed run of each program makes. -/
private structure StepTiming where
  base : Admission.PyLateV0.Program
  withSteps : Admission.PyLateV0.Program
  baseSteps : Nat
  withStepsSteps : Nat
  reps : Nat := 1

/-- The CPU times, in milliseconds, of `t.reps` calls of PyLate v0's run on the program without the
steps and of `t.reps` calls on the one with them, and whether each call charged its program's steps
without spending the budget. -/
private meta def StepTiming.times (t : StepTiming) : IO (Nat × Nat × Bool) := do
  let budget := Admission.PyLateV0.defaultBudget
  let (base, a) ← timeCalls t.reps (analyse budget) (· == (t.baseSteps, false)) t.base
  let (withSteps, b) ← timeCalls t.reps (analyse budget) (· == (t.withStepsSteps, false)) t.withSteps
  return (base, withSteps, a == t.reps && b == t.reps)

/-- The `StepTiming` of the `m` steps `op` after `prelude` on a value that may be any of `n`
objects of `kind`, with the number of calls that makes the steps take at least `targetMs`, or
`maxReps`. -/
private meta def stepTiming (pythonCmd dir : System.FilePath) (name kind prelude op : String)
    (m n : Nat) : IO (Except String StepTiming) := do
  match ← lower pythonCmd (dir / s!"{name}-{n}-0") (fanout kind prelude op 0 n),
      ← lower pythonCmd (dir / s!"{name}-{n}-{m}") (fanout kind prelude op m n) with
  | some base, some withSteps =>
    let budget := Admission.PyLateV0.defaultBudget
    let (baseSteps, s₁) := analyse budget base
    let (withStepsSteps, s₂) := analyse budget withSteps
    if s₁ || s₂ then return .error s!"{name}: a run spent the budget"
    if withStepsSteps ≤ baseSteps then
      return .error s!"{name}: for {n} objects, the {m} steps charged no step"
    let mut t : StepTiming := { base, withSteps, baseSteps, withStepsSteps }
    while t.reps < maxReps do
      let (b, w, _) ← t.times
      if w ≥ b + targetMs then break
      t := { t with reps := 2 * t.reps }
    return .ok t
  | _, _ => return .error s!"{name}: PyLate v0's reader refuses it"

/-- The least times, in milliseconds, of five runs of each of the two programs of `t₁` and of `t₂`,
the four programs alternating, and whether every call charged its program's steps. -/
private meta def leastStepTimes (t₁ t₂ : StepTiming) : IO ((Nat × Nat) × (Nat × Nat) × Bool) := do
  let mut l₁ := (0, 0)
  let mut l₂ := (0, 0)
  let mut ok := true
  for i in [0:5] do
    let (b₁, w₁, ok₁) ← t₁.times
    let (b₂, w₂, ok₂) ← t₂.times
    ok := ok && ok₁ && ok₂
    l₁ := if i == 0 then (b₁, w₁) else (min l₁.1 b₁, min l₁.2 w₁)
    l₂ := if i == 0 then (b₂, w₂) else (min l₂.1 b₂, min l₂.2 w₂)
  return (l₁, l₂, ok)

/-- The time, in milliseconds, that the steps take in a run of `t`'s calls: the least time of the
program with them less that of the program without them. -/
private meta def stepMs (least : Nat × Nat) : Int := (least.2 : Int) - (least.1 : Int)

/-- The time per charged step, in nanoseconds, of `t`'s steps, from the least times `least`. -/
private meta def nsPerStep (t : StepTiming) (least : Nat × Nat) : Int :=
  stepMs least * 1000000 / ((t.reps * (t.withStepsSteps - t.baseSteps) : Nat) : Int)

/-- The numbers of objects, `fewObjects` and `manyObjects`, between which the time per charged step
of a step that goes over the state once may grow at most twice. -/
public meta def fewObjects : Nat := 50

@[inherit_doc fewObjects]
public meta def manyObjects : Nat := 800

/-- The check that the time per charged step of the `m` steps `op` after `prelude` grows at most
twice from `fewObjects` to `manyObjects` objects of `kind`; it prints the times, and gives its
failures. When the steps take less than `floorMs` on either size, the runs start again with twice
as many calls on that size, up to `maxReps`. When the time per step at `manyObjects` exceeds its bound, the runs start
again, up to `confirmRounds` rounds in all, and the check fails only if every round exceeds it. -/
private meta def checkStepTime (pythonCmd dir : System.FilePath)
    (name kind prelude op : String) (m : Nat) : IO (Array String) := do
  match ← stepTiming pythonCmd dir name kind prelude op m fewObjects,
      ← stepTiming pythonCmd dir name kind prelude op m manyObjects with
  | .ok t₁, .ok t₂ =>
    let mut t₁ := t₁
    let mut t₂ := t₂
    let mut (l₁, l₂, ok) ← leastStepTimes t₁ t₂
    while (stepMs l₁ < floorMs && t₁.reps < maxReps) || (stepMs l₂ < floorMs && t₂.reps < maxReps) do
      if stepMs l₁ < floorMs then t₁ := { t₁ with reps := min maxReps (2 * t₁.reps) }
      if stepMs l₂ < floorMs then t₂ := { t₂ with reps := min maxReps (2 * t₂.reps) }
      (l₁, l₂, ok) ← leastStepTimes t₁ t₂
    let mut round := 1
    while nsPerStep t₂ l₂ > 2 * nsPerStep t₁ l₁ && round < confirmRounds do
      round := round + 1
      (l₁, l₂, ok) ← leastStepTimes t₁ t₂
    let per₁ := nsPerStep t₁ l₁
    let per₂ := nsPerStep t₂ l₂
    IO.println s!"\n{name}: {per₁} ns per charged step for {fewObjects} objects, {per₂} for {manyObjects} \
      ({t₁.reps} and {t₂.reps} calls)"
    let mut failures : Array String := #[]
    if !ok then
      failures := failures.push s!"{name}: a call didn't charge its program's steps within the budget"
    if stepMs l₁ < floorMs || stepMs l₂ < floorMs then
      failures := failures.push s!"{name}: the steps took {stepMs l₁} ms for {fewObjects} objects and \
        {stepMs l₂} ms for {manyObjects}, less than {floorMs} ms"
    if per₂ > 2 * per₁ then
      failures := failures.push s!"{name}: {per₂} ns per charged step for {manyObjects} objects, more than \
        twice {per₁} for {fewObjects}, in each of {round} rounds"
    return failures
  | .error e, _ | _, .error e => return #[e]

/-- The number of steps on one of `n` objects whose passes `runAll` checks. -/
public meta def fanoutCount : Nat := fanoutSteps.length + fanoutStepsAt.length

/-- The number of steps that go over the state once, whose time per step `runAll` checks. -/
public meta def onePassCount : Nat := onePassSteps.length

/-- The number of runs through 640 exception classes whose charged steps `runAll` checks. -/
public meta def opaqueCount : Nat := 2 * opaqueSteps.length

/-- The checks of the steps on one of `n` objects, of the steps that go over the state once and of
the runs through the program's exception classes; it throws if any fails. -/
public meta def runAll : IO Unit := withPython fun pythonCmd => IO.FS.withTempDir fun tmp => do
  let mut failures : Array String := #[]
  let mut checked := (0, 0, 0)
  -- Each step's passes, paid and unpaid. The step on `w`, which is one object, comes first, so that
  -- what the step does once in a run, e.g. building a table, is in `made`.
  let steps := fanoutSteps.map (fun (name, kind, cells, skipShows, op) =>
    (name, kind, cells, skipShows, 200, op)) ++ fanoutStepsAt
  for (name, kind, cells, skipShows, n, op) in steps do
    checked := (checked.1 + 1, checked.2)
    match ← measure pythonCmd (tmp / s!"{name}-made") (fanout kind (op "w") (op "v") 0 n),
        ← measure pythonCmd (tmp / s!"{name}-paid") (fanout kind (op "w") (op "v") 1 n) with
    | some made, some paid =>
      match ← measure pythonCmd (tmp / s!"{name}-unpaid") (fanout kind (op "w") (op "v") 1 n)
          (made.steps + 300) with
      | some unpaid =>
        let least := (n - 1) * (cells * n / 64)
        let paidBeats := paid.beats - made.beats
        let unpaidBeats := unpaid.beats - made.beats
        IO.println s!"\n{name}: {paid.steps - made.steps} charged steps (at least {least} asked), {paidBeats} heartbeats; unpaid: {unpaidBeats} heartbeats"
        if made.spent || paid.spent then failures := failures.push s!"{name}: the paid run spent the budget"
        else if paid.steps - made.steps < least then
          failures := failures.push s!"{name}: {paid.steps - made.steps} charged steps, fewer than {least}"
        if !unpaid.spent || unpaid.steps ≤ made.steps then
          failures := failures.push s!"{name}: the unpaid run didn't reach the step and spend the budget"
        else if skipShows && 2 * unpaidBeats ≥ paidBeats then
          failures := failures.push s!"{name}: {unpaidBeats} heartbeats unpaid, at least half of {paidBeats} paid"
        else if 100 * unpaidBeats ≥ 99 * paidBeats then
          failures := failures.push s!"{name}: {unpaidBeats} heartbeats unpaid, at least 99% of {paidBeats} paid"
      | none => failures := failures.push s!"{name}: PyLate v0's reader refuses it"
    | _, _ => failures := failures.push s!"{name}: PyLate v0's reader refuses it"
  for (name, kind, prelude, op, m) in onePassSteps do
    checked := (checked.1, checked.2.1 + 1, checked.2.2)
    failures := failures ++ (← checkStepTime pythonCmd tmp name kind prelude op m)
  -- A call of an opaque builtin, and a sort's key, which the rule doesn't follow, go through the
  -- program's 640 exception classes: one step per 64 of them, and, after 64 more names, a pass over
  -- the state for each class beyond the first.
  let names := "\n".intercalate ((List.range 64).map fun i => s!"a{i} = {i}")
  for (name, prelude, op) in opaqueSteps do
    for (label, before, least) in [(name, prelude, 640 / 64),
        (s!"{name} after 64 names", names ++ "\n" ++ prelude, 640 - 1)] do
      checked := (checked.1, checked.2.1, checked.2.2 + 1)
      let dir := label.replace " " "-"
      match ← measure pythonCmd (tmp / s!"{dir}-made") (fanout "exception" before op 0 640),
          ← measure pythonCmd (tmp / s!"{dir}-call") (fanout "exception" before op 1 640) with
      | some made, some call =>
        IO.println s!"\n{label}: {call.steps - made.steps} charged steps for 640 exception classes"
        if made.spent || call.spent || call.steps - made.steps < least then
          failures := failures.push s!"{label}: {call.steps - made.steps} charged steps for 640 exception classes, fewer than {least}"
      | _, _ => failures := failures.push s!"{label}: PyLate v0's reader refuses it"
  if !failures.isEmpty then
    throw <| .userError s!"AdmissionBudgetTest: {", ".intercalate failures.toList}"
  IO.println s!"AdmissionBudgetTest: each of the {checked.1} steps on one of n objects pays for each of them or skips them, each of the {checked.2.1} steps that go over the state once grows at most twice in time per charged step from {fewObjects} to {manyObjects} objects, and each of the {checked.2.2} runs through 640 exception classes charges for them"

end StrataPython.AdmissionBudgetTest
