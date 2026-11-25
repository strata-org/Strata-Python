/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython
meta import StrataPython.Admission
meta import StrataPython.ReadPython
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # How the admission pass's time grows

Runs `Admission.check` on generated programs of two sizes, `n` and `4 * n`, three times each (five
for those of `alwaysTimed`), with the sizes alternating, so that a slow phase of the machine slows
both, and takes each size's least time and least heartbeats (`IO.getNumHeartbeats`, which counts
the runtime's small allocations). The time is the CPU time of the thread that runs the check
(`cpuNanos`), which doesn't count the time that the thread waits for a CPU on a busy machine. A
pass that is linear in the program's size does about four times as much work on `4 * n`, and a
quadratic one up to sixteen times. The heartbeat ratio is the deterministic check: the machine's
load doesn't change it, so its bound is tight, five times (`heartbeatFactor`). The time ratio is a
loose check for quadratic work that doesn't allocate, once that work dominates the run; at these
sizes only the heartbeat check catches the known regressions of `submodule_reads`,
`string_constants` and `twice_bound_names`. The time bound is eight times (`factor`), the geometric
mean of four and sixteen, with 100 ms of slack. A walk that copies the scopes' names at every node
is quadratic on `assignments`, a scan of the top-level statements at every read of a submodule is
quadratic on `submodule_reads`, and a walk of each function's body for every scope that encloses it
is quadratic on `nested_functions`, whose functions are nested `n` deep: with them, the larger
program's heartbeats are about 16, 7 and 13 times the smaller one's. PyLate v0's reader, which runs
on `nested_functions`, takes more than linear time in the depth of nested functions, which Python's
limit of 100 indentation levels bounds, so that program's heartbeat bound is seven times. A copy
of a function's names for each comprehension or `lambda` in it is quadratic on `scope_bindings`,
about 14 times. A walk of a type alias's value at each of its nodes is quadratic on `literal_keys`,
and a cell that gets a new literal at each store through a name that may be any key is quadratic on
`literal_key_stores`, whose larger program has 8000 keys and 100 stores. The keys take most of the
work of its smaller program,
so a linear pass takes about twice as long on the larger one, and a quadratic one about five times:
its time bound is four times, and its heartbeat bound three times. Following a type alias's value at
each read is exponential on `alias_doubling`. Computing the kinds of a class's bases anew at each
read of the class is exponential on `diamond_annotation`, an annotation that reads the last class of
a ladder of `n` diamonds of classes, and on `diamond_stub_return`, a stub that returns it. The
ladder's MROs hold about `9n²/2` classes in all, which the class rules read, so the ladder alone
takes about six times the heartbeats at 16 diamonds as at 4: the heartbeat bound of these two
programs is eight times. Walking all the subclasses of a class each time that the stub rule reaches
the class is quadratic on `subclass_stub_return`, a stub that returns a class with `n` subclasses,
each of which names it as its base. A scan of the top-level statements at each name bound once to a
string is quadratic on `string_constants`, and one at each name bound twice is quadratic on
`twice_bound_names`. Resolving each method call's receiver through a chain of aliases anew is
quadratic on `alias_chain_reads`. Resolving a conditional expression's two values separately is
exponential on `conditional_base_chain`, and deciding separately for each branch of an `if`
statement whether a name may be subscripted already is exponential on `if_branch_subscript_chain`,
which the pass rejects. The first two programs and `scope_bindings` import a program module, which
PyLate v0's reader refuses, so PyLate v0 doesn't analyse their main module and their time is that of
the pass's own rules. `analysed_comprehension_bindings` pins a quadratic cost that stays: PyLate v0
analyses that program, one function that binds `n` names to dict comprehensions, and its loop and
comprehension fixpoints join and compare the whole abstract state at each round, and each
allocation rebuilds the state's maps. Its budget bounds its charged steps, not its time
(`PyLateV0.defaultBudget`). The program takes 12 to 16 times the heartbeats at `4 * n`, as a
quadratic cost does, so its heartbeat bound is twenty times, which a cost worse than quadratic
exceeds, and its time bound 32 times.

When the machine's load changes between the small and the large runs, as it does in a build of the
whole package, the time ratio of linear work can pass its bound. In one such build, a program whose
heartbeats grow about six times took eleven times the wall-clock time at `4 * n`. So the time
bounds are checked only with `ADMISSION_SPEED_TIME=1`, e.g. on a quiet machine with
`ADMISSION_SPEED_TIME=1 lake env lean StrataPythonTestExtra/AdmissionSpeedTest.lean`, except for
`module_statements`, `parameterless_defs` and `comment_lines` (`alwaysTimed`). A quadratic
regression of these counts no heartbeats, e.g. a quicksort, which swaps in place, in place of the
merge sort `sortArray`, or a copy of the rest of the source text at each of its bytes. So their
time bound is checked on every run, and is seven times: linear work stays near four times, also
under load, and these regressions give eleven to fourteen times. The test always checks the
heartbeat bounds, and that the fastest run of each size takes less than ten minutes
(`timeLimitMs`), so that a program that takes far too long fails in the build too.
-/

namespace StrataPython.AdmissionSpeedTest

open StrataPython (withPython)
open StrataPython.Dyn.TestUtil (compilePython)

/-- A generated program: its modules for size `n`, each as the module's name and source. -/
private structure SpeedProgram where
  name : String
  n : Nat
  modules : Nat → List (String × String)
  /-- The most that the time for `4 * n` may be, as a multiple of the time for `n`, with 100 ms of
  slack. Checked only with `ADMISSION_SPEED_TIME=1`, unless `alwaysTimed`. -/
  factor : Nat := 8
  /-- The most that the heartbeats for `4 * n` may be, as a multiple of the heartbeats for `n`. -/
  heartbeatFactor : Nat := 5
  /-- Whether the pass admits the program at both sizes. -/
  admitted : Bool := true
  /-- Whether the time bound is checked on every run, from five runs of each size: for a program
  whose quadratic regression counts no heartbeats, e.g. a sort that swaps in place or a copy of a
  whole array. -/
  alwaysTimed : Bool := false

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
  { name := "literal_keys", n := 2000, modules := fun n => [("main", literalKeys n 20)] },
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
  { name := "literal_key_stores", n := 25, factor := 4, heartbeatFactor := 3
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

private meta def parse (pythonCmd tmpDir pyFile : System.FilePath) :
    IO (Array (StrataPython.stmt StrataDDM.SourceRange)) := do
  let ionPath ← compilePython pythonCmd pyFile tmpDir
  let bytes ← StrataDDM.Util.readBinInputSource ionPath.toString
  match StrataPython.readPythonStrataBytes ionPath.toString bytes with
  | .ok stmts => pure stmts
  | .error msg => throw <| .userError s!"Failed to read Ion: {msg}"

/-- The parsed modules of `prog` at size `n`. -/
private meta def load (pythonCmd tmpDir : System.FilePath) (prog : SpeedProgram) (n : Nat) :
    IO (Array StrataPython.Admission.Module) := do
  let mods := prog.modules n
  let mut modules : Array StrataPython.Admission.Module := #[]
  for (name, source) in mods do
    let dir := tmpDir / s!"{prog.name}-{n}" / name
    IO.FS.createDirAll dir
    let file := dir / "m.py"
    IO.FS.writeFile file source
    let isPackage := mods.any fun (m, _) => m.startsWith (name ++ ".")
    modules := modules.push { name, stmts := ← parse pythonCmd dir file, isPackage, source }
  return modules

/-- The CPU time in nanoseconds that the current thread has run, the first field of
`/proc/thread-self/schedstat`, or the monotonic clock where Linux doesn't give it, e.g. on macOS.
Linux updates it in steps of about 10 ms, so a timed program's smaller size takes about 100 ms or
more. -/
private meta def cpuNanos : IO Nat := do
  let cpu ← try
      let s ← IO.FS.readFile "/proc/thread-self/schedstat"
      pure ((s.splitOn " ").head?.bind String.toNat?)
    catch _ => pure none
  match cpu with
  | some t => if t > 0 then return t else IO.monoNanosNow
  | none => IO.monoNanosNow

/-- One run of `Admission.check` on `modules`: its CPU time in milliseconds (`cpuNanos`), its
heartbeats, and whether it admits them. The check runs on the current thread: it starts no task. -/
private meta def run (modules : Array StrataPython.Admission.Module) : IO (Nat × Nat × Bool) := do
  let start ← cpuNanos
  let beats ← IO.getNumHeartbeats
  let verdict := StrataPython.Admission.check (if start == 0 then #[] else modules)
  -- Print the verdict before the clock is read again, so that it is computed in between.
  let admitted := verdict.admitted
  IO.print (if admitted then "." else "x")
  let beats' ← IO.getNumHeartbeats
  return (((← cpuNanos) - start) / 1000000, beats' - beats, admitted)

/-- The least time and the least heartbeats of `runs` runs on `small` and `runs` on `large`, which
alternate, and whether the pass admits each. -/
private meta def measure (small large : Array StrataPython.Admission.Module) (runs : Nat) :
    IO ((Nat × Nat × Bool) × (Nat × Nat × Bool)) := do
  let mut s := (0, 0, true)
  let mut l := (0, 0, true)
  for i in [0:runs] do
    let a ← run small
    let b ← run large
    s := if i == 0 then a else (min s.1 a.1, min s.2.1 a.2.1, a.2.2)
    l := if i == 0 then b else (min l.1 b.1, min l.2.1 b.2.1, b.2.2)
  return (s, l)

/-- The most time, in milliseconds, that the fastest run of each size may take, whether or not the
time bounds are checked. -/
private meta def timeLimitMs : Nat := 600000

#eval withPython fun pythonCmd => IO.FS.withTempDir fun tmpDir => do
  let mut failures : Array String := #[]
  let timed := (← IO.getEnv "ADMISSION_SPEED_TIME") == some "1"
  for prog in programs do
    let ((small, smallBeats, a1), (large, largeBeats, a2)) ←
      measure (← load pythonCmd tmpDir prog prog.n) (← load pythonCmd tmpDir prog (4 * prog.n))
        (if prog.alwaysTimed then 5 else 3)
    IO.println (s!"\n{prog.name}: {small} ms and {smallBeats} heartbeats for {prog.n}, " ++
      s!"{large} ms and {largeBeats} heartbeats for {4 * prog.n}")
    if a1 != prog.admitted || a2 != prog.admitted then
      let expected :=
        if prog.admitted then "rejected, expected admitted" else "admitted, expected rejected"
      failures := failures.push s!"{prog.name}: {expected}"
    if (timed || prog.alwaysTimed) && large > prog.factor * small + 100 then
      failures := failures.push (s!"{prog.name}: {large} ms for {4 * prog.n}, " ++
        s!"more than {prog.factor} times {small} ms for {prog.n}")
    if max small large > timeLimitMs then
      failures := failures.push s!"{prog.name}: {max small large} ms, more than {timeLimitMs} ms"
    if largeBeats > prog.heartbeatFactor * smallBeats then
      failures := failures.push (s!"{prog.name}: {largeBeats} heartbeats for {4 * prog.n}, " ++
        s!"more than {prog.heartbeatFactor} times {smallBeats} for {prog.n}")
  if !failures.isEmpty then
    throw <| IO.userError s!"AdmissionSpeedTest: {", ".intercalate failures.toList}"
  let checked := if timed then "time and heartbeat bounds" else "heartbeat bound"
  IO.println s!"AdmissionSpeedTest: every program stays within its {checked}"

end StrataPython.AdmissionSpeedTest
