/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import StrataPython.Admission
public meta import StrataPythonTest.Util.Python
public meta import StrataPythonTest.Admission.TimeUtil

/-! # How the admission pass's time grows

The checks of `StrataPythonTestExtra/AdmissionSpeedTest.lean` and `AdmissionSpeedHeavyTest.lean`.
They run `Admission.check` on generated programs of two sizes, `n` and `4 * n`. A pass that is
linear in the program's size does about four times as much work on `4 * n`, and a quadratic one up
to sixteen times. Two checks compare the sizes: one counts heartbeats, and one measures time.

The heartbeat check (`checkHeartbeats`) runs in Lean's interpreter, from an `#eval` of each test
file: `AdmissionSpeedHeavyTest.lean` checks the programs marked `heavy`, and `AdmissionSpeedTest.lean`
the others, so that the two files run in parallel. Each program runs once on its smaller size, whose
heartbeats also count allocations that happen only once in a process, and then once on each size.
The heartbeats (`IO.getNumHeartbeats`) count the runtime's small allocations, and the interpreter
allocates at almost every step, so they grow with the pass's work, also with work that allocates
nothing in compiled code. E.g. a scan of the module's names at each read of a submodule makes the
heartbeats of `submodule_reads` grow 15.2 times interpreted, but 4.0 times compiled. The machine's
load doesn't change the heartbeats, so their bound is tight, five times (`heartbeatFactor`). A walk
that copies the scopes' names at every node is quadratic on `assignments`, a scan of the top-level
statements at every read of a submodule is quadratic on `submodule_reads`, and a walk of each
function's body for every scope that encloses it is quadratic on `nested_functions`, whose
functions are nested `n` deep: with them, the larger program's heartbeats are about 16, 7 and 13
times the smaller one's. PyLate v0's reader, which runs on `nested_functions`, takes more than
linear time in the depth of nested functions, which Python's limit of 100 indentation levels
bounds, so that program's heartbeat bound is seven times. A copy of a function's names for each
comprehension or `lambda` in it is quadratic on `scope_bindings`, about 14 times. A walk of a type
alias's value at each of its nodes is quadratic on `literal_keys`, and a cell that gets a new
literal at each store through a name that may be any key is quadratic on `literal_key_stores`,
whose larger program has 8000 keys and 100 stores. The keys take most of the work of its smaller
program, so a linear pass takes about twice as long on the larger one, and a quadratic one about
five times: its time bound is four times, and its heartbeat bound three times. Following a type
alias's value at each read is exponential on `alias_doubling`. Computing the kinds of a class's
bases anew at each read of the class is exponential on `diamond_annotation`, an annotation that
reads the last class of a ladder of `n` diamonds of classes, and on `diamond_stub_return`, a stub
that returns it. The ladder's MROs hold about `9n²/2` classes in all, which the class rules read,
so the ladder alone takes about six times the heartbeats at 16 diamonds as at 4: the heartbeat bound
of these two programs is eight times. Walking all the subclasses of a class each time that the stub
rule reaches the class is quadratic on `subclass_stub_return`, a stub that returns a class with `n`
subclasses, each of which names it as its base. A scan of the top-level statements at each name
bound once to a string is quadratic on `string_constants`, and one at each name bound twice is
quadratic on `twice_bound_names`. Resolving each method call's receiver through a chain of aliases
anew is quadratic on `alias_chain_reads`. Resolving a conditional expression's two values separately
is exponential on `conditional_base_chain`, and deciding separately for each branch of an `if`
statement whether a name may be subscripted already is exponential on `if_branch_subscript_chain`,
which the pass rejects. The first two programs and `scope_bindings` import a program module, which
PyLate v0's reader refuses, so PyLate v0 doesn't analyse their main module and their time is that of
the pass's own rules. `analysed_comprehension_bindings` pins a quadratic cost that stays: PyLate v0
analyses that program, one function that binds `n` names to dict comprehensions, and its loop and
comprehension fixpoints join and compare the whole abstract state at each round, and each
allocation rebuilds the state's maps. Its budget bounds its charged steps, not its time
(`PyLateV0.defaultBudget`). The program takes 12 to 16 times the heartbeats at `4 * n`, as a
quadratic cost does, so its heartbeat bound is twenty times, which a cost worse than quadratic
exceeds, and its time bound 32 times. The heartbeat check also checks that each run takes less than
ten minutes (`timeLimitMs`), so that a program that takes far too long fails in the build too.

The heartbeat check first checks that the admission pass's code runs in Lean's interpreter
(`requireInterpreted`): 100,000 steps of a loop on a `UInt64`, `Admission.uint64Steps`, count at
least 100,000 heartbeats there, and almost none in compiled code. The loop is in the `StrataPython`
library, which holds all of the pass's code, so `requireInterpreted` fails if the heartbeat check
runs in a compiled executable, or with that library's native code loaded. The test driver runs each
test file with plain `lean`, which loads no native code of this package. The time check, which runs
compiled, checks that `requireInterpreted` fails there.

The time check (`runAll`) runs compiled, through the executable `admissionTests speed`
(`Scripts/admissionTests.lean`). Each time is the CPU time of the thread that runs the check
(`cpuNanos`), which doesn't count the time that the thread waits for a CPU on a busy machine. It is
the least of five runs of each size, with the sizes alternating, so that a slow phase of the machine
slows both, and each run makes enough calls that the smaller size takes at least 200 ms
(`Growth.check`). Each call must give the program's verdict (`admitted`). The time bound is eight
times (`factor`), the geometric mean of four and sixteen, with 20 ms of slack. It catches quadratic
work that doesn't allocate, once that work dominates the run. In a build, only the heartbeat check
catches the known regressions of `submodule_reads`, `string_constants` and `twice_bound_names`,
because their time bounds are checked only with `ADMISSION_SPEED_TIME=1` (below).

When the machine is busy, the time ratio of linear work can pass its bound: `string_constants` and
`twice_bound_names` grow about 6.6 and 6.3 times on a quiet machine, and about 8.4 times in a build
of the whole package. So the time bounds are checked only with `ADMISSION_SPEED_TIME=1`, e.g. on a
quiet machine with `ADMISSION_SPEED_TIME=1 lake env lean StrataPythonTestExtra/AdmissionSpeedTest.lean`,
except for `module_statements`, `parameterless_defs` and `comment_lines` (`alwaysTimed`). A quadratic
regression of these counts no heartbeats, e.g. a quicksort with a fixed pivot, which swaps in place,
in place of the merge sort `sortArray`, or a copy of the rest of the source text at each of its
bytes. So their time bound is checked on every run, and is seven times: linear work stays near four
times, also under load, and these regressions give thirteen to eighteen times.
-/

namespace StrataPython.AdmissionSpeedTest

open StrataPython (withPython)
open StrataPython.AdmissionTimeUtil

/-- A generated program: its modules for size `n`, each as the module's name and source. -/
private structure SpeedProgram where
  name : String
  n : Nat
  modules : Nat → List (String × String)
  /-- The most that the time for `4 * n` may be, as a multiple of the time for `n`, with 20 ms of
  slack. Checked only with `ADMISSION_SPEED_TIME=1`, unless `alwaysTimed`. -/
  factor : Nat := 8
  /-- The most that the heartbeats for `4 * n` may be, as a multiple of the heartbeats for `n`. -/
  heartbeatFactor : Nat := 5
  /-- Whether the pass admits the program at both sizes. -/
  admitted : Bool := true
  /-- Whether the time bound is checked on every run: for a program whose quadratic regression counts
  no heartbeats, e.g. a sort that swaps in place or a copy of a whole array. -/
  alwaysTimed : Bool := false
  /-- Whether `StrataPythonTestExtra/AdmissionSpeedHeavyTest.lean` checks the program's heartbeats,
  instead of `AdmissionSpeedTest.lean`: the programs whose interpreted runs take the longest, so
  that the two files take about as long, and run in parallel. -/
  heavy : Bool := false

/-- A list `xs` and a dict `d` of the literal keys `"s0"` to `"s{n-1}"`, a name `x` that may be
any of them, and `stores` stores `d[x] = i`. -/
private meta def literalKeys (n stores : Nat) : String :=
  let keys := ", ".intercalate ((List.range n).map fun i => s!"'s{i}'")
  let entries := ", ".intercalate ((List.range n).map fun i => s!"'s{i}': {i}")
  "xs = [" ++ keys ++ "]\nd = {" ++ entries ++ "}\nx = xs[0]\nfor s in xs:\n    x = s\n" ++
    String.join ((List.range stores).map fun i => s!"d[x] = {i}\n")

/-- The functions `f0` to `f{n-1}`, each defined in the one before it, each with 10 assignments,
and a call of `f0`. -/
private meta def nestedFunctions (n : Nat) : String :=
  let pad (k : Nat) := "".pushn ' ' (4 * k)
  let opens := (List.range n).map fun i => s!"{pad i}def f{i}(a):\n" ++
    String.join ((List.range 10).map fun j => s!"{pad (i + 1)}x{j} = {j}\n")
  let closes := (List.range n).reverse.map fun i =>
    pad (i + 1) ++ (if i + 1 == n then "return a\n" else s!"return f{i + 1}(a)\n")
  String.join opens ++ String.join closes ++ "\n\nprint(f0(1))\n"

/-- A ladder of `n` diamonds of classes: `A0`, and for each `i` from 1 to `n`, `B{i}` and `C{i}`,
each with the base `A{i-1}`, and `A{i}` with the bases `B{i}` and `C{i}`. -/
private meta def diamondLadder (n : Nat) : String :=
  "class A0:\n    pass\n\n\n" ++ String.join ((List.range n).map fun j =>
    s!"class B{j + 1}(A{j}):\n    pass\n\n\nclass C{j + 1}(A{j}):\n    pass\n\n\n" ++
      s!"class A{j + 1}(B{j + 1}, C{j + 1}):\n    pass\n\n\n")

private meta def programs : List SpeedProgram := [
  -- A function with `n` assignments.
  { name := "assignments", n := 500
    modules := fun n => [("a", "y = 1\n"), ("main", "import a\n\n\ndef h():\n" ++
      String.join ((List.range n).map fun i => s!"    x{i} = {i}\n") ++ "    return x0\n\n\nh()\n")] },
  -- `n` top-level reads of a submodule.
  { name := "submodule_reads", n := 1000
    modules := fun n => [("pkg", ""), ("pkg.b", "real = 3\n"),
      ("main", "import pkg.b\n" ++ String.join ((List.range n).map fun i =>
        s!"x{i} = pkg.b.real\n"))] },
  -- `n` functions, each with 10 assignments, each but the first defined in the one before it.
  { name := "nested_functions", n := 10, heartbeatFactor := 7
    modules := fun n => [("main", nestedFunctions n)] },
  -- A function with `n` names, each bound once to a dict comprehension, and `n` names, each bound
  -- once to a `lambda` with a parameter.
  { name := "scope_bindings", n := 100
    modules := fun n => [("a", "y = 1\n"), ("main", "import a\n\n\ndef h() -> int:\n" ++
      String.join ((List.range n).map fun i =>
        s!"    x{i} = " ++ "{k: True for k in [\"a\"]}\n" ++ s!"    f{i} = lambda b: b\n") ++
      "    return len(x0)\n\n\nh()\n")] },
  -- A function with `n` names, each bound once to a dict comprehension, which PyLate v0 analyses.
  { name := "analysed_comprehension_bindings", n := 25, factor := 32, heartbeatFactor := 20
    modules := fun n => [("main", "def h() -> int:\n" ++
      String.join ((List.range n).map fun i => s!"    x{i} = " ++ "{k: True for k in [\"a\"]}\n") ++
      "    return len(x0)\n\n\nh()\n")] },
  -- A list and a dict of `n` literal keys, and 20 stores through a name that may be any key.
  { name := "literal_keys", n := 2000, heavy := true
    modules := fun n => [("main", literalKeys n 20)] },
  -- `n` aliases, each of which reads the one below it twice, read in a signature and in a
  -- function body: each alias is followed once.
  { name := "alias_doubling", n := 50
    modules := fun n => [("main", "from typing import Union\n\nA0 = int\n" ++
      String.join ((List.range n).map fun i => s!"A{i + 1} = Union[A{i}, A{i}]\n") ++
      s!"\n\ndef f(y: A{n}) -> None:\n    x: A{n} = 0\n    print(x, y)\n")] },
  -- A ladder of `n` diamonds of classes, and an annotation that reads its last class.
  { name := "diamond_annotation", n := 4, heartbeatFactor := 8
    modules := fun n =>
      [("main", diamondLadder n ++ s!"def f(x: A{n}) -> None:\n    print(x)\n")] },
  -- A ladder of `n` diamonds of classes, and a stub that returns its last class.
  { name := "diamond_stub_return", n := 4, heartbeatFactor := 8
    modules := fun n => [("main", diamondLadder n ++ s!"def g() -> A{n}:\n    ...\n")] },
  -- `n` classes with the base `A0`, and a stub that returns `A0`.
  { name := "subclass_stub_return", n := 50
    modules := fun n => [("main", "class A0:\n    pass\n\n\n" ++
      String.join ((List.range n).map fun i => s!"class A{i + 1}(A0):\n    pass\n\n\n") ++
      "def g() -> A0:\n    ...\n")] },
  -- 8000 literal keys, and `n` stores: at `4 * n`, 100 stores.
  { name := "literal_key_stores", n := 25, factor := 4, heartbeatFactor := 3, heavy := true
    modules := fun n => [("main", literalKeys 8000 n)] },
  -- `n` top-level names, each bound once to a string.
  { name := "string_constants", n := 1000
    modules := fun n => [("main", String.join ((List.range n).map fun i => s!"a{i} = 's{i}'\n") ++
      "print(a0)\n")] },
  -- `n` top-level names, each bound twice.
  { name := "twice_bound_names", n := 1000
    modules := fun n => [("main", String.join ((List.range n).map fun i =>
      s!"a{i} = {i}\na{i} = {i + 1}\n") ++ "print(a0)\n")] },
  -- A chain of `n` names, each bound to a conditional expression that reads the one before it
  -- twice, as a class's base.
  { name := "conditional_base_chain", n := 4
    modules := fun n => [("main", "c = len('ab') == 2\n\n\nclass A0:\n    pass\n\n\n" ++
      String.join ((List.range n).map fun i => s!"A{i + 1} = A{i} if c else A{i}\n") ++
      s!"\n\nclass C(A{n}):\n    pass\n")] },
  -- A chain of `n` names, each bound in both branches of one `if` statement to the one before it,
  -- as the head of a subscripted base. The pass rejects a subscript of the program class `P`.
  { name := "if_branch_subscript_chain", n := 5, admitted := false
    modules := fun n => [("main", "class P(list):\n    pass\n\n\nc = True\n" ++
      "if c:\n    A0 = P\nelse:\n    A0 = P\n" ++
      String.join ((List.range n).map fun i =>
        s!"if c:\n    A{i + 1} = A{i}\nelse:\n    A{i + 1} = A{i}\n") ++
      s!"\n\nclass C(A{n}[int]):\n    pass\n")] },
  -- `n` classes, each of whose methods reads a private attribute, which the member rules look up
  -- under the class's mangled name, and a name bound once to a list, whose type they follow; and
  -- `n` aliases of `int` in a chain, which only `isinstance` reads.
  { name := "member_reads", n := 100
    modules := fun n => [("main", String.join ((List.range n).map fun i =>
      s!"class C{i}:\n    def __init__(self) -> None:\n        self.__x = [{i}]\n\n" ++
      s!"    def m(self) -> int:\n        xs = [1]\n        return len(self.__x) + xs.count(1)\n\n\n") ++
      "T0 = int\n" ++ String.join ((List.range n).map fun i => s!"T{i + 1} = T{i}\n") ++
      s!"print(isinstance(1, T{n}), C0().m())\n")] },
  -- An import, then `n` pairs of module-level statements. The nesting check sorts their regions,
  -- which come in the walk's order: a quicksort in place of `sortArray`, e.g. `Array.qsort`, would
  -- take quadratic time on them.
  { name := "module_statements", n := 250, factor := 7, alwaysTimed := true
    modules := fun n => [("lib", "def f(i):\n    return i\n"), ("main", "import lib\n" ++
      String.join ((List.range n).map fun i => s!"r{i} = lib.f({i})\nprint(r{i})\n"))] },
  -- `n` functions without parameters, whose ranges the pass sorts in the walk's order: a quicksort
  -- with a fixed pivot in place of `sortArray` would take quadratic time on them.
  { name := "parameterless_defs", n := 375, factor := 7, alwaysTimed := true
    modules := fun n => [("main", String.join ((List.range n).map fun i =>
      s!"def f{i}():\n    return 0\n\n\n"))] },
  -- A statement and `n` comment lines, which only the checks of the source text read: a check that
  -- copies the text at each of its bytes would take quadratic time on them.
  { name := "comment_lines", n := 8000, factor := 7, alwaysTimed := true
    modules := fun n => [("main", "x = 1\n" ++
      String.join ((List.range n).map fun i => s!"# comment line {i}\n"))] },
  -- A chain of `n` names, each bound once to the one before it, and `n` method calls on the last
  -- one, whose receiver the member rules resolve through the chain.
  { name := "alias_chain_reads", n := 250
    modules := fun n => [("main", "a0 = [1]\n" ++
      String.join ((List.range (n - 1)).map fun i => s!"a{i + 1} = a{i}\n") ++
      String.join ((List.range n).map fun i => s!"a{n - 1}.append({i})\n"))] }]


/-- The parsed modules of `prog` at size `n`. -/
private meta def load (pythonCmd tmpDir : System.FilePath) (prog : SpeedProgram) (n : Nat) :
    IO (Array StrataPython.Admission.Module) := do
  let mods := prog.modules n
  let mut modules : Array StrataPython.Admission.Module := #[]
  for (name, source) in mods do
    let isPackage := mods.any fun (m, _) => m.startsWith (name ++ ".")
    let stmts ← parseSource pythonCmd (tmpDir / s!"{prog.name}-{n}" / name) "m" source
    modules := modules.push { name, stmts, isPackage, source }
  return modules

/-- One run of `Admission.check` on `modules`: its CPU time in milliseconds (`cpuNanos`), its
heartbeats, and whether it admits them. The check runs on the current thread: it starts no task. -/
private meta def run (modules : Array StrataPython.Admission.Module) : IO (Nat × Nat × Bool) := do
  let start ← cpuNanos
  let beats ← IO.getNumHeartbeats
  -- The check reads `start` and `beats`, so that it can't start before both are read: `start` is
  -- never 0, and a fresh thread's first heartbeat count can be 0.
  let verdict := StrataPython.Admission.check (if start + beats == 0 then #[] else modules)
  -- Print the verdict before the clock is read again, so that it is computed in between.
  let admitted := verdict.admitted
  IO.print (if admitted then "." else "x")
  let beats' ← IO.getNumHeartbeats
  return (((← cpuNanos) - start) / 1000000, beats' - beats, admitted)

/-- The heartbeats that 100,000 steps of `Admission.uint64Steps` count: at least 100,000 in Lean's
interpreter, and at most a few dozen in compiled code. -/
private meta def canaryHeartbeats : IO Nat := do
  let sink ← IO.mkRef (0 : UInt64)
  let beats ← IO.getNumHeartbeats
  -- The steps start from `beats`, so that they can't run before it is read, and their result is
  -- stored before the heartbeats are read again, so that they can't run after.
  sink.set (Admission.uint64Steps 100000 beats.toUInt64)
  return (← IO.getNumHeartbeats) - beats

/-- Throw unless the admission pass's code runs in Lean's interpreter, which the heartbeat check
needs: 100,000 steps of `Admission.uint64Steps` must count at least 10,000 heartbeats. -/
public meta def requireInterpreted (label : String) : IO Unit := do
  let beats ← canaryHeartbeats
  if beats < 10000 then
    throw <| IO.userError s!"{label}: 100000 steps on a UInt64 counted {beats} heartbeats, fewer \
      than 10000, so the admission pass runs compiled, but the heartbeat check needs it \
      to run in Lean's interpreter"

/-- The most time, in milliseconds, that a run of the heartbeat check may take. -/
private meta def timeLimitMs : Nat := 600000

/-- The heartbeat check of the programs whose `heavy` is `heavy`, for the test file `label`; it
throws if the admission pass doesn't run in Lean's interpreter (`requireInterpreted`), if a
program's heartbeats grow more than `heartbeatFactor` times, if a run takes more than
`timeLimitMs`, or if a run doesn't give the program's verdict. -/
public meta def checkHeartbeats (label : String) (heavy : Bool) : IO Unit :=
  withPython fun pythonCmd => IO.FS.withTempDir fun tmpDir => do
  requireInterpreted label
  let progs := programs.filter (·.heavy == heavy)
  if progs.isEmpty then throw <| IO.userError s!"{label}: no program to check"
  let mut failures : Array String := #[]
  for prog in progs do
    let small ← load pythonCmd tmpDir prog prog.n
    let large ← load pythonCmd tmpDir prog (4 * prog.n)
    let (_, _, a0) ← run small
    let (smallMs, smallBeats, a1) ← run small
    let (largeMs, largeBeats, a2) ← run large
    IO.println (s!"\n{prog.name}: {smallMs} ms and {smallBeats} heartbeats for {prog.n}, " ++
      s!"{largeMs} ms and {largeBeats} heartbeats for {4 * prog.n}")
    if a0 != prog.admitted || a1 != prog.admitted || a2 != prog.admitted then
      let expected :=
        if prog.admitted then "rejected, expected admitted" else "admitted, expected rejected"
      failures := failures.push s!"{prog.name}: {expected}"
    if max smallMs largeMs > timeLimitMs then
      failures := failures.push s!"{prog.name}: {max smallMs largeMs} ms, more than {timeLimitMs} ms"
    if largeBeats > prog.heartbeatFactor * smallBeats then
      failures := failures.push (s!"{prog.name}: {largeBeats} heartbeats for {4 * prog.n}, " ++
        s!"more than {prog.heartbeatFactor} times {smallBeats} for {prog.n}")
  if !failures.isEmpty then
    throw <| IO.userError s!"{label}: {", ".intercalate failures.toList}"
  IO.println s!"{label}: each of the {progs.length} programs stays within its heartbeat bound"

/-- The number of programs. -/
public meta def programCount : Nat := programs.length

/-- The number of programs whose time bound `runAll` checks: every program with `all`, and those
of `alwaysTimed` without it. -/
public meta def timedCount (all : Bool) : Nat :=
  (programs.filter fun p => all || p.alwaysTimed).length

/-- The time check of the programs of `alwaysTimed`, or of every program with
`ADMISSION_SPEED_TIME=1`; it prints each one's least times, and throws if any fails. -/
public meta def runAll : IO Unit := withPython fun pythonCmd => IO.FS.withTempDir fun tmpDir => do
  let all := (← IO.getEnv "ADMISSION_SPEED_TIME") == some "1"
  let mut failures : Array String := #[]
  -- This check runs compiled, so the heartbeat check's canary must fail here.
  if (← (requireInterpreted "AdmissionSpeedTest").toBaseIO) matches .ok () then
    failures := failures.push "requireInterpreted passes in compiled code"
  let mut checked := 0
  for prog in programs do
    if all || prog.alwaysTimed then
      let small ← load pythonCmd tmpDir prog prog.n
      let large ← load pythonCmd tmpDir prog (4 * prog.n)
      failures := failures ++ (← Growth.check
        { name := prog.name, f := fun modules => StrataPython.Admission.check modules
          ok := fun verdict => verdict.admitted == prog.admitted
          small, large, factor := prog.factor })
      checked := checked + 1
  if !failures.isEmpty then
    throw <| IO.userError s!"AdmissionSpeedTest: {", ".intercalate failures.toList}"
  IO.println s!"AdmissionSpeedTest: {checked} of the {programs.length} programs stay within their \
    time bound"

end StrataPython.AdmissionSpeedTest
