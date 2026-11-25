/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.SemDiff

/-! # The semantics stops at its depth limits

Two programs, each of which CPython 3.12 runs past its stack limit: a recursion
5,000 deep under a handler of `RecursionError`, and the `repr` of a list nested 20,000 deep, built
by a loop, under one.  The semantics stops each with a gap where its counts pass their limits, past
900 Python frames and past 9,000 C levels (`docs/PythonToDyn.md` §13), not with a result CPython
does not give; the traces of `pydyn run` are pinned.  Needs the compiled `pydyn`.
-/

namespace StrataPython.DepthGapTest

/-- The programs, each with its pinned trace. -/
private meta def cases : List (String × String × String) := [
  ("recursion", "def f(n):\n    if n == 0:\n        return True\n    return f(n - 1)\n\n\
      try:\n    ok = f(5000)\nexcept RecursionError:\n    ok = False\nassert ok\n",
    "--- stdout 0\n\n--- gap Python call depth over 900\n"),
  ("nestedRepr", "a = []\nfor i in range(20000):\n    a = [a]\ntry:\n    s = repr(a)\n    ok = True\n\
      except RecursionError:\n    ok = False\nprint(ok, len(s) if ok else -1)\n",
    "--- stdout 0\n\n--- gap a C recursion depth over 9000\n")]

#eval show IO Unit from do
  unless ← SemDiff.pydynPath.pathExists do
    throw <| .userError s!"{SemDiff.pydynPath} is missing: build it with `lake build pydyn`"
  IO.FS.withTempDir fun tmp => do
    let mut failures : Array String := #[]
    for (name, src, want) in cases do
      let file := tmp / s!"{name}.py"
      IO.FS.writeFile file src
      match ← SemDiff.runOurs file with
      | .trace got => unless got == want do failures := failures.push s!"{name}: {got.quote}"
      | _ => failures := failures.push s!"{name}: the translator rejects it"
    IO.println s!"DepthGapTest: {cases.length - failures.size}/{cases.length} as pinned"
    unless failures.isEmpty do
      for f in failures do IO.println f
      throw <| .userError s!"DepthGapTest: {failures.size} failure(s)"

end StrataPython.DepthGapTest
