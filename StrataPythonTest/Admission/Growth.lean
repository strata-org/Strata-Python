/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import StrataPython.Admission
public meta import StrataPython.Dyn.Scope
public meta import StrataPythonTest.Util.Python
public meta import StrataPythonTest.Admission.TimeUtil

/-! # How three steps of the admission pass grow with the module

The checks of `StrataPythonTestExtra/AdmissionGrowthTest.lean`, which runs them compiled, through
the executable `admissionTests growth` (`Scripts/admissionTests.lean`). Each times one step of the
admission pass on a module and on one four times larger (`Growth`), and fails when the time grows
more than seven times (for the lowering, nine on assignments and eight on `pass` statements), so
that a step that is quadratic in the module's size fails:

* PyLate v0's lowering of a module (`PyLateV0.lowerModule`), on top-level assignments, and on
  top-level `pass` statements, each of which it must lower;
* the bindings of `__debug__` (`PyScope.debugBindings`), on the same assignments, none of which
  binds it;
* PyLate v0's run (`runProgramDefault`, then `unreached`), on top-level functions without
  parameters, each of which it must analyse within its budget.

In a release build, where many tests run at once, the lowering's time grows up to about 7 times on
assignments and up to about 5.7 times on `pass` statements, because less of the larger module stays
in a core's share of the cache. So its bound on assignments is nine times. In local runs, alone and
beside 16 copies of these timings, a lowering that appends each statement's results to a list grew
17 to 23 times on assignments. One that copies its array of results at each push grew only 11 to 14
times on assignments, close to the bound, also when it ran beside a release build. On `pass`
statements, where each statement's own lowering costs less, that copy grew 15 to 16 times, so the
check on them has a bound of eight. The check on assignments stays for a cost that is quadratic in
the assigned names, which `pass` statements don't have.

None of these steps allocates more for a quadratic cost of this kind, so a heartbeat count can't
see it: the checks time them. -/

public meta section

namespace StrataPython.AdmissionGrowth

open StrataPython (withPython)
open StrataPython.AdmissionTimeUtil
open StrataPython.Admission

/-- `n` top-level assignments `x{i} = {i}`. -/
def assignments (n : Nat) : String :=
  String.join ((List.range n).map fun i => s!"x{i} = {i}\n")

/-- `n` top-level `pass` statements. -/
def passes (n : Nat) : String :=
  String.join (List.replicate n "pass\n")

/-- `n` top-level functions `f{i}` without parameters. -/
def parameterlessDefs (n : Nat) : String :=
  String.join ((List.range n).map fun i => s!"def f{i}():\n    return 0\n\n\n")

/-- The statements of `source`, parsed by CPython, and PyLate v0's relabelled copy of them. -/
def load (pythonCmd tmpDir : System.FilePath) (name source : String) :
    IO (Array (StrataPython.stmt StrataDDM.SourceRange) × Array PyLateV0.PyStmt) := do
  let stmts ← parseSource pythonCmd (tmpDir / name) "m" source
  return (stmts, PyLateV0.Label.relabel (PyLateV0.Label.Src.of source) stmts)

/-- PyLate v0's lowering of `body`, which must succeed. -/
def lowered (body : Array PyLateV0.PyStmt) : IO PyLateV0.Program :=
  match PyLateV0.lowerModule body with
  | .ok p => pure p
  | .err es => throw <| .userError s!"lowerModule refused the module: {es.size} violations"

/-- Whether PyLate v0 lowered a module. -/
def isOk : PyLateV0.Va PyLateV0.Program → Bool
  | .ok _ => true
  | .err _ => false

/-- Whether PyLate v0's run of `program`, as the admission pass runs it, stays within its budget,
and which of the program's functions it doesn't analyse. -/
def pyLateRun (program : PyLateV0.Program) : Bool × List String :=
  let (_, ctx) := (PyLateV0.RuleDriven.runProgramDefault program).run
    { policy := PyLateV0.Policy.audit }
  (ctx.budgetSpent, PyLateV0.unreached ctx)

/-- Run the four checks, print each one's least times, and throw if any fails. -/
def runAll : IO Unit := withPython fun pythonCmd => IO.FS.withTempDir fun tmpDir => do
  let (stmtsS, bodyS) ← load pythonCmd tmpDir "assignments-small" (assignments 4000)
  let (stmtsL, bodyL) ← load pythonCmd tmpDir "assignments-large" (assignments 16000)
  let (_, passesS) ← load pythonCmd tmpDir "passes-small" (passes 4000)
  let (_, passesL) ← load pythonCmd tmpDir "passes-large" (passes 16000)
  let (_, defsS) ← load pythonCmd tmpDir "defs-small" (parameterlessDefs 3000)
  let (_, defsL) ← load pythonCmd tmpDir "defs-large" (parameterlessDefs 12000)
  let programS ← lowered defsS
  let programL ← lowered defsL
  let mut failures : Array String := #[]
  failures := failures ++ (← Growth.check
    { name := "lowerModule on assignments", f := PyLateV0.lowerModule, ok := isOk
      small := bodyS, large := bodyL, factor := 9 })
  failures := failures ++ (← Growth.check
    { name := "lowerModule on pass statements", f := PyLateV0.lowerModule, ok := isOk
      small := passesS, large := passesL, factor := 8 })
  failures := failures ++ (← Growth.check
    { name := "debugBindings", f := StrataPython.Dyn.PyScope.debugBindings
      ok := (·.isEmpty), small := stmtsS, large := stmtsL })
  failures := failures ++ (← Growth.check
    { name := "PyLate v0's run", f := pyLateRun
      ok := fun (spent, unreached) => !spent && unreached.isEmpty
      small := programS, large := programL })
  if !failures.isEmpty then
    throw <| IO.userError s!"AdmissionGrowth: {", ".intercalate failures.toList}"
  IO.println "AdmissionGrowth: from a module to one 4 times larger, the lowering grows at most 9 \
    times on assignments and 8 times on pass statements, and the other 2 steps at most 7 times"

end StrataPython.AdmissionGrowth

end
