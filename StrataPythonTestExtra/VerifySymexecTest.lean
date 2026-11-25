/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import Strata.Languages.Core
meta import StrataDyn.Verify.Symexec
import StrataDDM.Integration.Lean.HashCommands

/-! # Strata's symbolic-execution verifier, run in process

Hand-made Core programs, verified by Strata (the version that the build links) in process, with z3
on the `PATH`. This is a runtime test, run from `StrataPythonTestExtra/` by `lake test`.

- The solver's lookup on a search path (`Symexec.solverPathIn`).
- The verdicts (`Symexec.verdict`): a check that fails on every run, at check level full, and a
  check that fails on one of two paths, kept apart, are never proved; a check whose model call
  elimination can't vouch for can't be verified; a check that z3 can't decide with model finding off
  is unknown; Strata's evaluator settles a literal `assert false` and `assert true` without the
  solver's raw answer. Each assert's log has an entry named `solver.val`, and no answer has axioms
  dropped.
- The run's settings: a loop in a graph runs, cut at its head by Strata, and branches that meet again
  run; a run over the path limit stops with an error, and merged at every join it has one path.
  Strata runs the solver through the run's wrapper, which gives it z3's hard limit; at the deadline,
  every later query stops and the run gives "budget".
- A solver that prints "timeout" or "unknown" leaves a check that z3 proves unknown.
-/

namespace Strata.Dyn.Verify.SymexecExtraTest

open Strata.Dyn.Verify StrataDDM

meta section

/-- The solver: z3 on the `PATH`. -/
def solver : String := "z3"

/-- The full path of the solver, from the `PATH`. -/
def solverPath : IO String := do
  let path := (← IO.getEnv "PATH").getD ""
  for d in path.splitOn ":" do
    let p : System.FilePath := (d : System.FilePath) / solver
    if ← p.pathExists then return p.toString
  throw <| .userError "z3 is not on the PATH"

/-- The Core program of a DDM program. -/
def coreOf (p : StrataDDM.Program) : IO Core.Program := do
  let (prog, errs) := Strata.Core.getProgram p
  unless errs.isEmpty do throw <| .userError s!"translation: {errs}"
  return prog

/-- Verify the Core program of the DDM program `p` (`coreOf`) in the folder `dir / name`, with the
solver `s` and the options
adjusted by `adjust`. -/
def runIn (dir : System.FilePath) (name : String) (p : StrataDDM.Program)
    (adjust : Core.VerifyOptions → Core.VerifyOptions := id) (s : String := solver) :
    IO Core.VCResults := do
  match ← Symexec.run (← coreOf p) { solver := s, vcDir := dir / name, timeoutSeconds := 5 } adjust with
  | .ok r => return r
  | .error e => throw <| .userError s!"{name}: {repr e}"

/-- The one result labelled `l`. -/
def result (r : Core.VCResults) (l : String) : IO Core.VCResult := do
  match (r.filter (·.obligation.label == l)).toList with
  | [x] => return x
  | xs => throw <| .userError s!"{l}: {xs.length} results"

/-- The verdict of the result labelled `l`. -/
def verdictOf (r : Core.VCResults) (l : String) : IO Verdict := return Symexec.verdict (← result r l)

/-- Whether a path of outcome `o` has a log entry named `name`. -/
def hasRaw (name : String) (o : Core.VCOutcome) : Bool :=
  (Symexec.paths o).any fun p => p.solverLog.any fun arr => arr.any (·.phase == name)

/-- Fail with `msg` unless `b`. -/
def check (b : Bool) (msg : String) : IO Unit := unless b do throw <| .userError msg

/-- An executable shell script `name` in `dir` with the body `body`. -/
def script (dir : System.FilePath) (name body : String) : IO String := do
  let p := dir / name
  IO.FS.writeFile p ("#!/bin/sh\n" ++ body ++ "\n")
  IO.setAccessRights p { user := { read := true, write := true, execution := true } }
  return p.toString

-- The solver's lookup on a search path (`Symexec.solverPathIn`): as `execvp`, it passes over a
-- folder named z3 and a file z3 without its execute permission, and takes the first z3 that is a
-- regular file that this process may run; it skips an empty entry.
#eval show IO Unit from IO.FS.withTempDir fun dir => do
  let (a, b, c) := (dir / "a", dir / "b", dir / "c")
  IO.FS.createDirAll (a / "z3")
  IO.FS.createDirAll b
  IO.FS.createDirAll c
  IO.FS.writeFile (b / "z3") "#!/bin/sh\n"
  IO.FS.writeFile (c / "z3") "#!/bin/sh\n"
  IO.setAccessRights (c / "z3") { user := { read := true, write := true, execution := true } }
  let want ← IO.FS.realPath (c / "z3")
  check ((← Symexec.solverPathIn s!":{a}:{b}:{c}" "z3") == some want) "solverPathIn: the runnable z3"
  check ((← Symexec.solverPathIn s!"{a}:{b}" "z3") == none) "solverPathIn: no runnable z3"

/-! ## Programs -/

/-- A: a1 fails on every run that reaches it; a2 is `assert false`, a3
`assert true`. -/
def A : StrataDDM.Program :=
#strata
program Core;
procedure A(x : int) {
  assume [px]: int.gt(x, 0);
  assert [a1]: int.lt(x, 0);
  assert [a2]: false;
  assert [a3]: true;
};
#end

/-- B: b1 holds on the then-path and fails on the else-path. -/
def B : StrataDDM.Program :=
#strata
program Core;
procedure B(x : int) {
  var y : int;
  if (int.gt(x, 0)) { y := 1; } else { y := 0; }
  assert [b1]: y == 1;
};
#end

/-- C: the callee's contract says only r > 0, so c1's model is one that call
elimination can't vouch for. -/
def C : StrataDDM.Program :=
#strata
program Core;
procedure Callee(out r : int)
spec { ensures [e]: int.gt(r, 0); }
{ r := 1; };
procedure Caller() {
  var r : int;
  call Callee(out r);
  assert [c1]: int.gt(r, 5);
};
#end

/-- Q: with model finding off, z3 can't decide q1. -/
def Q : StrataDDM.Program :=
#strata
program Core;
procedure Q(f : Map int int, n : int) {
  assume [qf]: forall i : int :: { f[i] } int.gt(f[i], f[int.add(i, 1)]);
  assert [q1]: int.gt(f[0], f[n]);
};
#end

/-- T1: a false fact over maps, which the axiom of the map update in `check` refutes, a cover and
an assert. -/
def T1 : StrataDDM.Program :=
#strata
program Core;
procedure P(m0: Map int int) {
  assume [F]: forall m : Map int int :: { m[0] } m[0] == 5;
  cover [c]: true;
  assert [check]: m0[0 := 7][0] == 8;
};
#end

/-- A loop in a CFG body, with a check after it. -/
def Loop : StrataDDM.Program :=
#strata
program Core;
procedure P(n : int, out y : int)
cfg entry {
  entry: { y := 0; goto loop; }
  loop: { branch (int.lt(y, n)) goto body else goto done; }
  body: { y := int.add(y, 1); goto loop; }
  done: { assert [l]: int.ge(y, 0); return; }
};
#end

/-- Two branches of a graph that meet again, without a cycle. -/
def Diamond : StrataDDM.Program :=
#strata
program Core;
procedure P(n : int, out y : int)
cfg entry {
  entry: { branch (int.lt(0, n)) goto pos else goto neg; }
  pos: { y := 1; goto join; }
  neg: { y := 2; goto join; }
  join: { assert [d]: int.gt(y, 0); return; }
};
#end

/-- 14 branches in a row: 16,384 paths when no path is merged. -/
def Wide : StrataDDM.Program :=
#strata
program Core;
procedure P(x0 : bool, x1 : bool, x2 : bool, x3 : bool, x4 : bool, x5 : bool, x6 : bool,
    x7 : bool, x8 : bool, x9 : bool, x10 : bool, x11 : bool, x12 : bool, x13 : bool) {
  var y : int;
  y := 0;
  if (x0) { y := int.add(y, 1); } else { }
  if (x1) { y := int.add(y, 1); } else { }
  if (x2) { y := int.add(y, 1); } else { }
  if (x3) { y := int.add(y, 1); } else { }
  if (x4) { y := int.add(y, 1); } else { }
  if (x5) { y := int.add(y, 1); } else { }
  if (x6) { y := int.add(y, 1); } else { }
  if (x7) { y := int.add(y, 1); } else { }
  if (x8) { y := int.add(y, 1); } else { }
  if (x9) { y := int.add(y, 1); } else { }
  if (x10) { y := int.add(y, 1); } else { }
  if (x11) { y := int.add(y, 1); } else { }
  if (x12) { y := int.add(y, 1); } else { }
  if (x13) { y := int.add(y, 1); } else { }
  assert [w]: int.ge(y, 0);
};
#end

/-! ## Verdicts -/

#eval show IO Unit from IO.FS.withTempDir fun dir => do
  -- a1 at check level full: the first entry of its log is the satisfiability check's unsat, and the
  -- reported validity is sat.
  let full ← runIn dir "afull" A (fun o => { o with checkLevel := .full })
  check ((← verdictOf full "a1") == .cannotVerify) "a1 at check level full"
  -- The evaluator settles a2's satisfiability and a3's validity: no raw answer of that kind.
  let some (.ok a2) := (← result full "a2").outcome |> some | throw <| .userError "a2"
  check (!hasRaw "solver.sat" a2) "a2 has a raw satisfiability answer"
  let some (.ok a3) := (← result full "a3").outcome |> some | throw <| .userError "a3"
  check (!hasRaw Symexec.solverVal a3) "a3 has a raw validity answer"
  check ((← verdictOf full "a3") == .proved) "a3"
  -- b1 per path: one path's validity is unsat, the other's sat.
  let perPath ← runIn dir "bpaths" B (fun o => { o with vcgen := .symexec .never })
  let some (.ok b1) := (← result perPath "b1").outcome |> some | throw <| .userError "b1"
  check (b1.mergedFrom.size == 2) "b1 has two paths"
  check ((← verdictOf perPath "b1") == .cannotVerify) "b1 per path"
  -- c1: z3's sat, which call elimination demotes to an unknown with a model.
  let c ← runIn dir "c" C
  let some (.ok c1) := (← result c "c1").outcome |> some | throw <| .userError "c1"
  check (c1.validityProperty matches .unknown (some _)) "c1's reported validity"
  check ((← verdictOf c "c1") == .cannotVerify) "c1"
  check ((← verdictOf c "e") == .proved) "e"
  -- q1: z3's own unknown.
  let q ← runIn dir "q" Q
  check ((← verdictOf q "q1") == .unknown) "q1"
  -- The log's entries by name, on the run's settings: each assert has a `solver.val` entry.
  let a ← runIn dir "a" A
  check ((← verdictOf a "a1") == .cannotVerify && (← verdictOf a "a3") == .proved) "A minimal"
  for r in a ++ c ++ q do
    let some (.ok o) := some r.outcome | throw <| .userError "outcome"
    check (hasRaw Symexec.solverVal o) s!"{r.obligation.label} has no solver.val entry"
  -- No answer of any run has axioms dropped.
  for r in full ++ perPath ++ c ++ q ++ a do
    match r.outcome with
    | .ok o => check ((Symexec.paths o).all (!·.axiomsDropped)) s!"{r.obligation.label}: axioms dropped"
    | .error _ => pure ()

/-! ## The run's settings -/

#eval show IO Unit from IO.FS.withTempDir fun dir => do
  -- A loop in a CFG body runs: Strata cuts it at its head, where `y` takes any value, so the check
  -- after the loop can't be verified.
  let lp ← runIn dir "loop" Loop
  check ((← verdictOf lp "l") == .cannotVerify) "loop: l"
  -- Branches of a graph that meet again run.
  let dm ← runIn dir "diamond" Diamond
  check ((← verdictOf dm "d") == .proved) "diamond: d"
  -- More than 10,000 paths, kept apart, stop the run with an error.
  match ← Symexec.run (← coreOf Wide) { solver, vcDir := dir / "wide", timeoutSeconds := 5 }
      (fun o => { o with vcgen := .symexec .never }) with
  | .ok _ => throw <| .userError "wide: no error"
  | .error (.failed e) => check ((e.splitOn "10000 paths").length > 1) s!"wide: {e}"
  | .error e => throw <| .userError s!"wide: {repr e}"
  -- Merged at every join, the same program has one path.
  let w ← runIn dir "wideMerged" Wide
  check ((← verdictOf w "w") == .proved) "wide merged"
  let some (.ok wo) := (← result w "w").outcome |> some | throw <| .userError "wide merged: no outcome"
  check ((Symexec.paths wo).size == 1) s!"wide merged: {(Symexec.paths wo).size} paths"
  -- Strata runs the solver through the run's wrapper, which gives it z3's hard limit `-T`.
  let argv := dir / "argv.txt"
  let logging ← script dir "log.sh" s!"echo \"$*\" >> '{argv}'\nexec {← solverPath} \"$@\""
  let lr ← runIn dir "logged" T1 (s := logging)
  check ((← verdictOf lr "check") == .proved) "logged: check"
  -- The wrapper that Strata ran is the run folder's "solver.sh".
  check (← (dir / "logged" / "solver.sh").pathExists) "logged: no solver.sh in the run's folder"
  let lines := (← IO.FS.readFile argv).trimAscii.toString.splitOn "\n"
  check (lines.length == 2 && lines.all (·.startsWith "-T:5 ")) s!"logged: {lines}"
  -- A solver that ignores its limits holds a query for 4 s; at the deadline, every later query
  -- stops at once, and the run gives "budget": the solver starts at most once, for the query that
  -- runs at the deadline.
  let lateLog := dir / "late.log"
  let slow ← script dir "slow4.sh" s!"echo start >> '{lateLog}'; sleep 4; echo unknown"
  let t0 ← IO.monoMsNow
  let br ← Symexec.run (← coreOf T1)
    { solver := slow, vcDir := dir / "late", timeoutSeconds := 1, deadline := some (t0 + 2000) }
  let t := (← IO.monoMsNow) - t0
  check (br matches .error .budget) "late: not budget"
  check (Symexec.incompleteOf .budget == { stage := "verifier", why := .budget }) "late: stage"
  let lateText ← if ← lateLog.pathExists then IO.FS.readFile lateLog else pure ""
  let starts := (lateText.splitOn "start").length - 1
  check (starts ≤ 1) s!"late: the solver started {starts} times"
  check (t < 60000) s!"late: {t} ms"

/-! ## Solver errors -/

#eval show IO Unit from IO.FS.withTempDir fun dir => do
  -- A solver that prints "timeout" (an error in Strata's result) or "unknown": the check `d`, which
  -- z3 proves, is unknown.
  for (name, out) in [("timeout", "timeout"), ("unknown", "unknown")] do
    let fake ← script dir s!"{name}.sh" s!"echo {out}"
    let r ← runIn dir name Diamond (s := fake)
    check ((← verdictOf r "d") == .unknown) s!"{name}: d's verdict"
  let some (.error (.solverTimeout _)) := (← result (← runIn dir "timeout2" Diamond (s := ← script dir "t2.sh" "echo timeout")) "d").outcome |> some
    | throw <| .userError "timeout: not a solver timeout"

end -- meta section

end Strata.Dyn.Verify.SymexecExtraTest
