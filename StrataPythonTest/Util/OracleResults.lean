/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public meta import Lean.Data.Json
public meta import StrataDyn.Exec.Diff

/-! # The results file of the CPython oracle's second backend

After a check run that passes, `CpythonOracleDynTest` writes `cpython_oracle/build_dyn/pyhard/`: one
row per compared program in `results.json` (`render`), with the program it ran and the log of its
run, so that a report can show each program's status without running the programs again.

A program's status comes from its verdict alone (`status`), so the file says no more than the test
checked. It rests on one invariant: the test accepts no documented difference (a `known` verdict
fails it, since no pinned trace of the semantics' run is kept), so a run that differs from CPython's
where `SemDiff.judge` compares fails the test, and no results file is written. -/

public meta section

namespace StrataPython.OracleResults

open Lean (Json)
open Strata.Dyn.Exec

/-- The schema that `results.json` names. -/
def schema : String := "pyhard-cpython-coverage/1"

/-- The status of a program with verdict `v`, and its reason (none for `passed`):
- `agree`: `passed`;
- a gap of the translator's refusal: `unsupported`;
- a gap where CPython's output is compared only up to its teardown: `partial`;
- a gap where CPython's run does not end in time, so nothing is compared: `error`;
- any other gap, which is `pydyn`'s own: `gap`;
- `syntax` (CPython and pydyn both refuse the program) and `known` (a documented difference, which
  this test never accepts): `error`, never `passed`.
The three fixed gap messages are `SemDiff.judge`'s own (`OracleResultsTest` pins them). -/
def status : Diff.Verdict → String × Option String
  | .agree => ("passed", none)
  | .gap msg =>
    if msg.startsWith "the translator does not support " then ("unsupported", some msg)
    else if msg.startsWith "CPython's output is compared only up to its first " then ("partial", some msg)
    else if msg.startsWith "CPython's run does not end in time" then ("error", some msg)
    else ("gap", some msg)
  | .syntax => ("error", some "CPython and pydyn both report a syntax error")
  | .known _ => ("error", some "a documented difference from CPython")

/-- One compared program: its stem, its test's file, class and method, and its verdict. -/
structure Row where
  stem : String
  file : String
  cls : String
  method : String
  verdict : Diff.Verdict

/-- What `results.json` holds: the CPython version, when the test ran, the compared stems in order,
the excluded methods with their buckets, and a row per compared program. -/
structure Results where
  cpython : String
  generated : String
  compared : Array String
  excluded : Array (String × String)
  rows : Array Row

/-- The JSON of `results.json`. -/
def render (r : Results) : Json :=
  Json.mkObj [
    ("schema", .str schema), ("problem", .null), ("cpython", .str r.cpython),
    ("generated", .str r.generated),
    ("compared", .arr (r.compared.map .str)),
    ("excluded", .arr (r.excluded.map fun (s, b) => Json.mkObj [("stem", .str s), ("bucket", .str b)])),
    ("programs", .arr (r.rows.map fun row =>
      let (st, reason) := status row.verdict
      Json.mkObj [("stem", .str row.stem), ("status", .str st),
        ("reason", match reason with | some m => .str m | none => .null),
        ("file", .str row.file), ("cls", .str row.cls), ("method", .str row.method)]))]

end StrataPython.OracleResults
