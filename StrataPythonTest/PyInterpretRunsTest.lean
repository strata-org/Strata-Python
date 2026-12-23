/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython.Cli
meta import Strata.Languages.Core.Verifier
import StrataDDM.Integration.Lean.HashCommands

meta section

/-! # `pyInterpret` on a recursive function outside its preconditions, and on a bodiless callee

`withPrecondChecks` guards the body of the recursive function `nth` by its precondition:
`if i >= 0 then body else nth$unguarded(l, i)`, where `nth$unguarded` has no body. The call
`nth(l, -1)` sits in the body of the function `wrap`, where no assertion checks it, so the run
reaches `nth$unguarded`. `pyInterpretRuns` gives it the default of its output type
(`Core.Program.defineAdded`), as `laurelInterpret` does: under `--pick-defaults` the run goes on
with `x = 0`, and by default it stops with "cannot decide". Without that default, both runs
stop at an expression that does not evaluate. Under `--pick-defaults` the outcome of `__main__`
rests on that default, and `pyInterpretOutcome` marks it, by the rule of `laurelInterpret`
(`Core.Program.interpretEntriesEval`).

The same holds of a call to a procedure without a body whose postcondition fixes its output
(`ensPgm`): the run, which ignores assumes, picks the default `0` for the output under
`--pick-defaults`, so `assert x == 0` holds on that default, and the entry is marked; by default
the run stops with "cannot decide". -/

namespace StrataPython.PyInterpretRunsTest

open Strata Core

private def pgm : StrataDDM.Program :=
#strata
program Core;

datatype L { Nil(), Cons(hd : int, tl : L) };

rec function nth(@[cases] l : L, i : int) : int
  requires [nth_pre]: int.ge(i, 0);
{ if L..isNil(l) then 7 else if i == 0 then L..hd(l) else nth(L..tl(l), int.sub(i, 1)) };

inline function wrap(l : L) : int { nth(l, int.sub(0, 1)) }

procedure |__main__|() {
  var x : int := wrap(Cons(1, Nil()));
  assert [x_zero]: x == 0;
};
#end

private def ensPgm : StrataDDM.Program :=
#strata
program Core;

procedure Seven(out r : int) spec { ensures [r_seven]: r == 7; };

procedure |__main__|() {
  var x : int;
  call Seven(out x);
  assert [x_zero]: x == 0;
};
#end

/-- The stop and the failures of each run `pyInterpretOutcome` makes of `pgm`, and the entries
    it marks, prepared as `pyInterpret` prepares a program: type-checked, with its preconditions
    asserted and its bodied functions unfolded. A stop before a read of a value the run would
    pick, which `pyInterpret` reports as "cannot decide", shows as `cannot decide`. -/
private def runsOf (pgm : StrataDDM.Program) (pickDefaults : Bool) : String :=
  let (cst, _) := TransM.run Inhabited.default (translateProgram pgm)
  match Core.typeCheck { VerifyOptions.default with verbose := .quiet } cst with
  | .error e => s!"type error: {e.message}"
  | .ok core => match Core.Program.withPrecondChecks core with
    | .error e => s!"checks error: {e.message}"
    | .ok checked => match (Core.Program.inlineBodiedFunctions checked).run with
      | .error d => s!"env error: {d}"
      | .ok E => match StrataPython.Cli.pyInterpretOutcome core checked E 10000 pickDefaults with
        | none => "no entry"
        | some (runs, picked) => toString (runs.map fun r =>
          let halt := match r.halt with
            | none => "none"
            | some .nondetChoiceUnsupported => "cannot decide"
            | some h => h.describe
          s!"halt={halt} failures={r.failures.map (·.1)}") ++ s!" picked={picked}"

/-- info: "[halt=none failures=[]] picked=[__main__]" -/
#guard_msgs in #eval runsOf pgm true

/-- info: "[halt=cannot decide failures=[]] picked=[]" -/
#guard_msgs in #eval runsOf pgm false

/-- info: "[halt=none failures=[]] picked=[__main__]" -/
#guard_msgs in #eval runsOf ensPgm true

/-- info: "[halt=cannot decide failures=[]] picked=[]" -/
#guard_msgs in #eval runsOf ensPgm false

end StrataPython.PyInterpretRunsTest

end
