/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public meta import StrataPython.ReadPython
public meta import StrataDDM.Util.IO
public meta import StrataPythonTest.Dyn.TestUtil

/-! # Timing the admission pass's steps

Helpers for the time checks of the admission tests, which run compiled: parsing a generated
program with CPython, the CPU time of the current thread, and the check that a function's time
grows at most a given number of times from an input to one four times larger. -/

public meta section

namespace StrataPython.AdmissionTimeUtil

open StrataPython.Dyn.TestUtil (compilePython)

/-- The statements of the Python source `source`, parsed by CPython (`pythonCmd`) from the file
`name.py` in `dir`. -/
def parseSource (pythonCmd dir : System.FilePath) (name source : String) :
    IO (Array (StrataPython.stmt StrataDDM.SourceRange)) := do
  IO.FS.createDirAll dir
  let file := dir / s!"{name}.py"
  IO.FS.writeFile file source
  let ionPath ← compilePython pythonCmd file dir
  let bytes ← StrataDDM.Util.readBinInputSource ionPath.toString
  match StrataPython.readPythonStrataBytes ionPath.toString bytes with
  | .ok stmts => pure stmts
  | .error msg => throw <| .userError s!"Failed to read Ion: {msg}"

/-- The CPU time in nanoseconds that the current thread has run, the first field of
`/proc/thread-self/schedstat`, or the monotonic clock where Linux doesn't give it, e.g. on macOS.
Linux updates it in steps of about 10 ms. -/
def cpuNanos : IO Nat := do
  let cpu ← try
      let s ← IO.FS.readFile "/proc/thread-self/schedstat"
      pure ((s.splitOn " ").head?.bind String.toNat?)
    catch _ => pure none
  match cpu with
  | some t => if t > 0 then return t else IO.monoNanosNow
  | none => IO.monoNanosNow

/-- The CPU time in milliseconds of the `reps` calls `f input` and the number of their results
that `ok` accepts. Each call's argument depends on the loop's index, so that the compiler can't
compute it once for all calls, and every call runs: the loop never stops early. -/
def timeCalls {α β : Type} [Inhabited α] (reps : Nat) (f : α → β) (ok : β → Bool) (input : α) :
    IO (Nat × Nat) := do
  let start ← cpuNanos
  let mut accepted := 0
  for i in [0:reps] do
    if ok (f (if i == reps then default else input)) then accepted := accepted + 1
  return (((← cpuNanos) - start) / 1000000, accepted)

/-- A check that a function's time grows at most `factor` times, with 20 ms of slack, from the
input `small` to `large`, which is four times larger. A linear function takes about four times
as long on `large`, and a quadratic one about sixteen times. Each time is the least of `runs`
runs of the same number of calls, with the two inputs alternating, so that a slow phase of the
machine slows both. -/
structure Growth (α β : Type) where
  name : String
  f : α → β
  /-- Whether a call gave the result that the check expects. Every call must. -/
  ok : β → Bool
  small : α
  large : α
  factor : Nat := 7
  runs : Nat := 5

/-- The least time, in milliseconds, that the calls on the smaller input may take: below it, the
clock's steps of about 10 ms make the ratio unreliable. -/
def floorMs : Nat := 100

/-- The time, in milliseconds, that `Growth.check` makes the calls on the smaller input take. -/
def targetMs : Nat := 200

/-- The most calls that `Growth.check` makes on one input in one run. -/
def maxReps : Nat := 16384

/-- The number of calls that the runs of `g` make on each input: the least power of two whose calls
on the smaller input take at least `targetMs`, or `maxReps`. A step that is slow on the smaller
input gets few calls, so that the check stays short when the step is quadratic. -/
def Growth.reps {α β : Type} [Inhabited α] (g : Growth α β) : IO Nat := do
  let mut reps := 1
  while reps < maxReps do
    let (t, _) ← timeCalls reps g.f g.ok g.small
    if t ≥ targetMs then break
    reps := 2 * reps
  return reps

/-- The least times, in milliseconds, of `g.runs` runs of `reps` calls on each input, the two
inputs alternating, and the failures of calls that didn't give the expected result. -/
def Growth.leastTimes {α β : Type} [Inhabited α] (g : Growth α β) (reps : Nat) :
    IO (Nat × Nat × Array String) := do
  let mut small := 0
  let mut large := 0
  let mut failures : Array String := #[]
  for i in [0:g.runs] do
    let (ts, as) ← timeCalls reps g.f g.ok g.small
    let (tl, al) ← timeCalls reps g.f g.ok g.large
    if as != reps || al != reps then
      failures := failures.push s!"{g.name}: {reps - as} calls on the smaller input and \
        {reps - al} on the larger one gave an unexpected result"
    small := if i == 0 then ts else min small ts
    large := if i == 0 then tl else min large tl
  return (small, large, failures)

/-- The number of rounds of runs that must all exceed a growth check's bound before it fails. -/
def confirmRounds : Nat := 3

/-- Run the growth check `g`, print its least times, and give its failures. When the calls on the
smaller input take less than `floorMs` in every run, because the machine was slow while `Growth.reps`
chose their number, the runs start again with twice as many calls, up to `maxReps`. When the larger
input's time exceeds the bound, the runs start again, up to `confirmRounds` rounds in all, and the
check fails only if every round exceeds it, so that one slow phase of the machine doesn't fail
it. -/
def Growth.check {α β : Type} [Inhabited α] (g : Growth α β) : IO (Array String) := do
  let mut reps ← g.reps
  let mut (small, large, failures) ← g.leastTimes reps
  while small < floorMs && reps < maxReps do
    reps := min maxReps (2 * reps)
    (small, large, failures) ← g.leastTimes reps
  let mut round := 1
  while large > g.factor * small + 20 && round < confirmRounds do
    round := round + 1
    (small, large, failures) ← g.leastTimes reps
  IO.println s!"{g.name}: {small} ms for the smaller input, {large} ms for the larger one \
    ({reps} calls each)"
  if small < floorMs then
    failures := failures.push s!"{g.name}: {small} ms for the smaller input with {maxReps} calls, \
      less than {floorMs} ms"
  if large > g.factor * small + 20 then
    failures := failures.push s!"{g.name}: {large} ms for the larger input, more than \
      {g.factor} times {small} ms, in each of {round} rounds"
  return failures

end StrataPython.AdmissionTimeUtil

end
