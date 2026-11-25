/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Verify.SymexecProps
meta import StrataDyn.Verify.Symexec

set_option autoImplicit false

/-! # Reading Strata's results

The verdict of hand-made results, by entry names: the reported validity's unsat proves whatever the
log holds; a reported sat can't be verified; an entry named `solver.val` with answer sat can't be
verified, unless its own path dropped axioms; an entry of another name, an unknown with a model and
a merged outcome whose sat path dropped axioms are unknown; the first entry of a log is never read
alone (in the shapes of the results of a check that fails on every run, and of one that fails on
one of two paths). The verifier's settings, z3's options, the solver wrapper and its file name, and
the stage of a run's error. -/

namespace Strata.Dyn.Verify.SymexecTest

open Strata Strata.Dyn.Verify Strata.Dyn.Verify.Symexec Imperative

/-- An obligation labelled `l`. -/
def ob (l : String) : ProofObligation Core.Expression :=
  { label := l, property := .assert, assumptions := [], obligation := HasBool.tt, metadata := #[] }

/-- An entry of a solver log. -/
def e (phase : String) (r : Core.SMT.Result) : Core.SolverPhaseLog := { phase, result := r }

/-- A path's outcome with validity `v`, the log `log` and the axioms-dropped flag `dropped`. -/
def path (v : Core.SMT.Result) (log : Array Core.SolverPhaseLog) (dropped : Bool := false) :
    Core.VCOutcome :=
  { satisfiabilityProperty := .unknown, validityProperty := v, solverLog := #[log], axiomsDropped := dropped }

/-- A result with the outcome `o`. -/
def res (o : Core.VCOutcome) : Core.VCResult := { obligation := ob "x", outcome := .ok o }

def sat : Core.SMT.Result := .sat []
def unknownM : Core.SMT.Result := .unknown (some [])

-- The reported unsat proves, whatever the log holds.
#guard verdict (res (path .unsat #[e "solver.val" sat])) == .proved
-- A reported sat can't be verified.
#guard verdict (res (path sat #[e "solver.val" sat])) == .cannotVerify
-- An error is unknown.
#guard verdict { obligation := ob "x", outcome := .error (.solverCrash "") } == .unknown
-- c1's shape: z3's sat, demoted by call elimination to an unknown with a model.
#guard verdict (res (path unknownM #[e "solver.val" sat, e "callElim" unknownM])) == .cannotVerify
-- The same on a path that dropped axioms: unknown.
#guard verdict (res (path unknownM #[e "solver.val" sat] (dropped := true))) == .unknown
-- Entries are read by name: a sat entry of another name, and an unknown with a model, are unknown.
#guard verdict (res (path .unknown #[e "solver.sat" sat, e "callElim" sat])) == .unknown
#guard verdict (res (path unknownM #[e "solver.val" unknownM])) == .unknown
#guard verdict (res (path .unknown #[])) == .unknown
-- a1 at check level full: the first entry is the satisfiability check's unsat; never proved.
#guard verdict (res (path sat #[e "solver.sat" .unsat, e "solver.val" sat])) == .cannotVerify

/-- A merged outcome of the paths `ps`, as `VCOutcome.merge` builds it: the merged flag is false, and
each path keeps its own. -/
def merged (v : Core.SMT.Result) (ps : Array Core.VCOutcome) : Core.VCOutcome :=
  { satisfiabilityProperty := .unknown, validityProperty := v, solverLog := ps.flatMap (·.solverLog),
    mergedFrom := ps }

-- b1 per path: the first path's unsat is not the verdict.
#guard verdict (res (merged sat #[path .unsat #[e "solver.val" .unsat], path sat #[e "solver.val" sat]])) ==
  .cannotVerify
-- Each path's own flag: the sat path dropped axioms, so the merged unknown stays unknown.
#guard verdict (res (merged .unknown #[path .unsat #[e "solver.val" .unsat],
  path unknownM #[e "solver.val" sat] (dropped := true)])) == .unknown
#guard verdict (res (merged .unknown #[path .unsat #[e "solver.val" .unsat],
  path unknownM #[e "solver.val" sat]])) == .cannotVerify

-- The settings: symbolic execution merged at every join, no pruning, check level minimal, one
-- solver at a time, not incremental, Strata's z3 options and the time limit.
def settings : Settings := { solver := "/opt/z3", vcDir := "/run/vc", timeoutSeconds := 5 }
#guard settings.options.vcgen == .symexec .always
#guard settings.options.vcDirectory == some "/run/vc"
#guard settings.options.removeIrrelevantAxioms == .Off
#guard settings.options.checkLevel == .minimal
#guard settings.options.checkMode == .deductive
#guard !settings.options.incremental && settings.options.parallelWorkers == 1
#guard !settings.options.alwaysGenerateSMT && !settings.options.skipSolver
#guard settings.options.solver == "/opt/z3" && settings.options.solverTimeout == 5
#guard settings.options.solverOptions == #[("smt.mbqi", "false"), ("auto_config", "false"), ("timeout", "5000")]
#guard solverVal == "solver.val"

-- The stage of a run's error.
#guard incompleteOf (.failed "boom") == { stage := "verifier", why := .failed "boom" }
#guard incompleteOf .budget == { stage := "verifier", why := .budget }

-- The wrapper that Strata runs as its solver: z3's hard limit, and an exit once the stop file
-- exists. A quote in a path gives none.
#guard solverScript "/opt/z3" "/run/vc/stop" 5 ==
  some "#!/bin/sh\nif [ -e '/run/vc/stop' ]; then exit 1; fi\nexec '/opt/z3' -T:5 \"$@\"\n"
#guard solverScript "/opt/it's/z3" "/run/vc/stop" 5 == none
#guard (settings.options "/run/vc/solver.sh").solver == "/run/vc/solver.sh"
-- The wrapper's file name is "solver.sh", never "z3" or "cvc5": a consumer that picks a solver's
-- flags by the last component of the solver's path must not take the wrapper for one of them.
#guard wrapperName == "solver.sh" && !["z3", "cvc5"].contains wrapperName

end Strata.Dyn.Verify.SymexecTest
