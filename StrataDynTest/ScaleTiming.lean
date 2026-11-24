/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

set_option autoImplicit false

/-!
# Timing a check at sizes `n` and `4n`

`scalesLinearly` checks an input of some size `n` and one of size `4n`, and, when timed, fails if
the larger one takes 8 times as long as the smaller one, or longer.  A check in linear time takes
about 4 times as long on the larger input, and one in quadratic time about 16 times, so the bound 8
lies between them.  The tests of `StrataDynTest/ScaleTest.lean` use it, and so do the scale tests
of other modules.  The tests are timed only with `DYN_SCALE_TIME=1`, run as
`DYN_SCALE_TIME=1 lake lean <the test module>`.
-/

namespace Strata.Dyn.ScaleTiming

public section

/-- The time in nanoseconds that the current thread has run on a CPU, which Linux gives as the
first field of the file `stat`, `/proc/thread-self/schedstat`, if the file is there and that field
is positive: it stays 0 when the kernel does not account it. -/
def threadCpuNanos? (stat : System.FilePath := "/proc/thread-self/schedstat") :
    IO (Option Nat) := do
  try
    let s ← IO.FS.readFile stat
    return (s.splitOn " ").head?.bind String.toNat? |>.filter (· > 0)
  catch _ => return none

/-- The clock that times the checks: the CPU time of the current thread (`threadCpuNanos?`), or the
monotonic clock where that is not available.  On a busy machine the thread waits for a CPU, and the
monotonic clock counts that wait while the CPU time does not, so the CPU time of a check grows with
its input alone.  It counts the current thread only, so a timed check must do all its work on that
thread: the checks timed with it are pure functions that start no task.  The bound of
`scalesLinearly` is set for these CPU times.  Where they are not available, as on macOS, the times
are wall-clock times, which a busy machine can still distort.  The clock is chosen once, so the two
ends of a timing come from the same one. -/
def clock : IO (IO Nat) := do
  if (← threadCpuNanos?).isSome then
    return do return (← threadCpuNanos?).getD 0
  else
    return IO.monoNanosNow

/-- Fail unless `check` gives `true` on both inputs that `inputs m` gives, one of size `m` and one
of size `4 * m`.  Without `DYN_SCALE_TIME=1`, check the inputs for `m = n` once each and time
nothing.  With it, also fail if checking the larger one takes 8 times as long as checking the
smaller one, or longer.  `clock` gives the times.  It compares the shortest of three times of each
input, so one run that the machine slows down does not change the result.  It times the smaller
input three times first.  It then times the larger one up to three times, and stops as soon as the
shortest time so far is less than 8 times the smaller one's.  Run `k` builds the inputs with
`m = n + k`.  A computation that uses no variable is a closed term, and compiled code computes it
only once.  The run number makes each run build and check its inputs again. -/
def scalesLinearly {α : Type} (what : String) (n : Nat) (inputs : Nat → α × α)
    (check : α → Bool) : IO Unit := do
  let wrong := IO.userError s!"{what}: the check gives false"
  unless (← IO.getEnv "DYN_SCALE_TIME") == some "1" do
    let (s, l) := inputs n
    unless check s && check l do throw wrong
    return
  let now ← clock
  let mut small : Nat := 0
  let mut larges : Array α := #[]
  for k in [0:3] do
    let (s, l) ← IO.lazyPure fun _ => inputs (n + k)
    let t0 ← now
    let ok ← IO.lazyPure fun _ => check s
    let t1 ← now
    unless ok do throw wrong
    small := if k = 0 then t1 - t0 else min small (t1 - t0)
    larges := larges.push l
  let mut large : Option Nat := none
  for l in larges do
    let t0 ← now
    let ok ← IO.lazyPure fun _ => check l
    let t1 ← now
    unless ok do throw wrong
    let t := (large.map (min (t1 - t0))).getD (t1 - t0)
    if t < 8 * small then return
    large := some t
  throw <| IO.userError s!"{what}: the larger input took \
    {(large.getD 0).toFloat / small.toFloat} times as long as the smaller one"

/-- The inputs of sizes `m` and `4 * m` that `f` builds. -/
def fourfold {α : Type} (f : Nat → α) (m : Nat) : α × α := (f m, f (4 * m))

end

-- Without the file, or with a first field of 0, `threadCpuNanos?` gives no CPU time, so `clock`
-- uses the monotonic clock.
#guard_msgs in
#eval do
  let dir ← IO.FS.createTempDir
  let zero := dir / "schedstat"
  IO.FS.writeFile zero "0 0 0\n"
  let missing ← threadCpuNanos? (dir / "missing")
  let unaccounted ← threadCpuNanos? zero
  IO.FS.removeDirAll dir
  unless missing.isNone && unaccounted.isNone do
    throw <| IO.userError "a CPU time without the kernel's accounting"

end Strata.Dyn.ScaleTiming
