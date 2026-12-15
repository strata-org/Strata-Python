/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPythonTest.Util.OracleResults
meta import StrataPythonTest.Util.SemDiff

/-! # The results file of the CPython oracle's second backend

Each verdict gets its status, never `passed` for a run that differs; the three fixed gap messages are
the ones that `SemDiff.judge` writes, so a change to one of them fails here instead of moving rows
between statuses; and `render` gives the fields of `results.json`. -/

namespace StrataPython.OracleResultsTest

open Lean (Json)
open Strata.Dyn.Exec
open StrataPython.OracleResults

#guard status .agree == ("passed", none)
#guard status (.gap "import of module re is not modelled yet") ==
  ("gap", some "import of module re is not modelled yet")
#guard status (.gap "the translator does not support match") ==
  ("unsupported", some "the translator does not support match")
#guard status (.gap "CPython's output is compared only up to its first 0 characters") ==
  ("partial", some "CPython's output is compared only up to its first 0 characters")
#guard status (.gap "CPython's run does not end in time, so the outputs are not compared") ==
  ("error", some "CPython's run does not end in time, so the outputs are not compared")
#guard status .syntax == ("error", some "CPython and pydyn both report a syntax error")
#guard status (.known "documented") == ("error", some "a documented difference from CPython")

/-- The status of `SemDiff.judge`'s verdict on what `pydyn run` gave and CPython's text. -/
private meta def judged (ours : SemDiff.Ours) (theirs : String) : Option (String × Option String) :=
  match SemDiff.judge "p" ours theirs none with
  | .ok v => some (status v)
  | .error _ => none

private meta def okRest : String := "--- outcome\nok\n"

-- The translator's refusal.
#guard judged (.unsupported ["match"]) (SemDiff.traceOf "" okRest) ==
  some ("unsupported", some "the translator does not support match")
-- A run that agrees with CPython up to its teardown point and in its outcome and globals.
#guard judged (.trace (SemDiff.traceOf "xyz" okRest))
    (SemDiff.traceOf "abc" okRest ++ SemDiff.teardownHeader ++ "0\n") ==
  some ("partial", some "CPython's output is compared only up to its first 0 characters")
-- CPython's run does not end in time, and the run is out of fuel.
#guard judged (.trace (SemDiff.traceOf "" "--- out of fuel\n")) SemDiff.endlessTrace ==
  some ("error", some "CPython's run does not end in time, so the outputs are not compared")
-- pydyn's own gap, after an output that agrees with CPython's.
#guard judged (.trace (SemDiff.traceOf "a" "--- gap built-in round is not modelled yet\n"))
    (SemDiff.traceOf "ab" okRest) ==
  some ("gap", some "built-in round is not modelled yet")
-- A run that differs from CPython's is no status at all: the test fails on it.
#guard judged (.trace (SemDiff.traceOf "x" okRest)) (SemDiff.traceOf "y" okRest) == none

private meta def results : Results :=
  { cpython := "3.12.15", generated := "2026-12-09T01:02:03Z",
    compared := #["test_a.A.test_x", "test_a.A.test_y"],
    excluded := #[("test_a.A.test_z", "oracleNotClean")],
    rows := #[⟨"test_a.A.test_x", "test_a.py", "A", "test_x", .agree⟩,
      ⟨"test_a.A.test_y", "test_a.py", "A", "test_y", .gap "built-in round is not modelled yet"⟩] }

private meta def s (t : String) : Json := .str t

/-- The expected `results.json` for `results`. -/
private meta def expected : Json := Json.mkObj [
  ("schema", s "pyhard-cpython-coverage/1"), ("problem", .null), ("cpython", s "3.12.15"),
  ("generated", s "2026-12-09T01:02:03Z"),
  ("compared", .arr #[s "test_a.A.test_x", s "test_a.A.test_y"]),
  ("excluded", .arr #[Json.mkObj [("stem", s "test_a.A.test_z"), ("bucket", s "oracleNotClean")]]),
  ("programs", .arr #[
    Json.mkObj [("stem", s "test_a.A.test_x"), ("status", s "passed"), ("reason", .null),
      ("file", s "test_a.py"), ("cls", s "A"), ("method", s "test_x")],
    Json.mkObj [("stem", s "test_a.A.test_y"), ("status", s "gap"),
      ("reason", s "built-in round is not modelled yet"),
      ("file", s "test_a.py"), ("cls", s "A"), ("method", s "test_y")]])]

-- The file reads back as the fields above (compared as compact text, which orders each object's keys).
#guard match Json.parse (render results).compress with
  | .ok j => j.compress == expected.compress
  | .error _ => false

end StrataPython.OracleResultsTest
