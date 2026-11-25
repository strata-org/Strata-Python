/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython.Dyn.PyCoreEnv.Typed
meta import StrataDyn.DDM
meta import StrataDyn.DDMRead
meta import StrataDyn.Env.WF

/-! # The typed-module check's cost

`Checked.check` of three shapes of one function, each at 2,000 and 8,000 blocks: a chain of
blocks that pass one exception along, each block's parameter to the next (`chain`); calls in
sequence, each outcome cased, every error to one handler (`calls`); and the same with a handler of
its own per call that returns the error (`rets`).  The check follows each value through every
parameter and tests each exit and each outcome's error edge, and must take time linear in the
blocks: the test fails if a shape's check at 8,000 blocks takes more than eight times its check
at 2,000, plus half a second, where linear time takes four and quadratic sixteen.  Only the
check's CPU time is measured, not the reading of the module, so that a busy host doesn't make it
fail.
-/

namespace StrataPython.PyCoreEnvScaleTest

open Strata.Dyn
open StrataPython.Dyn StrataPython.Dyn.PyCoreEnv

/-- A module whose function `f` passes one exception through `n` blocks, then returns it as an
error. -/
private meta def chain (n : Nat) : String := Id.run do
  let mut s := "module chain {\n  func @chain.f() -> base.Except(py.Value, py.Value) {\n" ++
    "    entry.0():\n      %e.0 : py.Value = pyc.newError(\"ValueError\", \"raised\")\n" ++
    "      jump ^b.1(%e.0)\n"
  for i in [1:n] do
    s := s ++ s!"    b.{i}(%x.{i} : py.Value):\n      jump ^b.{i+1}(%x.{i})\n"
  s := s ++ s!"    b.{n}(%x.{n} : py.Value):\n      %o.0 : base.Except(py.Value, py.Value) = \
    base.error[py.Value, py.Value](%x.{n})\n      ret(%o.0)\n  }\n}"
  return s

/-- `n` calls of `g` in sequence; with `own`, each call's error goes to a block of its own that
returns it, else all go to one. -/
private meta def calls (n : Nat) (own : Bool) : String := Id.run do
  let ex := "base.Except(py.Value, py.Value)"
  let mut s := s!"module calls \{\n  func @calls.g(%x.0 : py.Value) -> {ex} \{\n" ++
    s!"    entry.0(%x.0 : py.Value):\n" ++
    s!"      %r.0 : {ex} = base.ok[py.Value, py.Value](%x.0)\n      ret(%r.0)\n  }\n" ++
    s!"  func @calls.f(%v.0 : py.Value) -> {ex} \{\n    entry.0(%v.0 : py.Value):\n" ++
    s!"      %code.0 : base.Fn([py.Value], {ex}) = const @calls.g\n"
  for i in [0:n] do
    if i > 0 then s := s ++ s!"    b.{i}(%v.{i} : py.Value):\n"
    let err := if own then s!"h.{i}" else "h.0"
    s := s ++ s!"      %o.{i} : {ex} = base.callCode[[py.Value], {ex}](%code.0, %v.{i})\n" ++
      s!"      base.Except.case[py.Value, py.Value](%o.{i}) ^b.{i+1}() ^{err}()\n"
  s := s ++ s!"    b.{n}(%v.{n} : py.Value):\n" ++
    s!"      %done.0 : {ex} = base.ok[py.Value, py.Value](%v.{n})\n      ret(%done.0)\n"
  for i in [0:(if own then n else 1)] do
    s := s ++ s!"    h.{i}(%exc.{i} : py.Value):\n" ++
      s!"      %err.{i} : {ex} = base.error[py.Value, py.Value](%exc.{i})\n      ret(%err.{i})\n"
  return s ++ "  }\n}"

/-- This process's CPU time in ms, user and system, from `/proc/self/stat` (10 ms ticks). -/
private meta def cpuMs : IO Nat := do
  let stat ← IO.FS.readFile "/proc/self/stat"
  let fields := ((stat.splitOn ") ").getLastD "").splitOn " "
  return ((fields.getD 11 "0").toNat! + (fields.getD 12 "0").toNat!) * 10

/-- The CPU time of `Checked.check` of the module `text`, which it must accept. -/
private meta def checkMs (name text : String) : IO Nat := do
  match ← Module.read PyCoreEnv.env text name with
  | .error e => throw <| IO.userError s!"{name}: does not read:\n{e}"
  | .ok m =>
    let t0 ← cpuMs
    let accepted := (Checked.check m).toBool
    let t1 ← cpuMs
    unless accepted do throw <| IO.userError s!"PyCoreEnvScaleTest: {name} is refused"
    return t1 - t0

#eval show IO Unit from do
  let mut failures : Array String := #[]
  for (name, gen) in [("chain", chain), ("calls", (calls · false)), ("rets", (calls · true))] do
    let small ← checkMs name (gen 2000)
    let large ← checkMs name (gen 8000)
    IO.println s!"PyCoreEnvScaleTest: {name}: {small} ms at 2,000 blocks, {large} ms at 8,000"
    if large > 8 * small + 500 then
      failures := failures.push s!"{name}: {large} ms at 8,000 blocks, {small} ms at 2,000"
  unless failures.isEmpty do
    for f in failures do IO.println f
    throw <| IO.userError s!"PyCoreEnvScaleTest: {failures.size} shape(s) not linear"

end StrataPython.PyCoreEnvScaleTest
