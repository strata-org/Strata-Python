/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.Python

/-! # The contract operations over a dict of 100,000 keys fit 8 MB of native stack

The translator never emits the four contract operations below (PySpec models do), so no Python
program runs them by itself.
`semProbe` runs, natively and with 8 MB of native stack (`LEAN_STACK_SIZE_KB`), a Python program
whose function `mk` makes the dict of the 100,000 `str` keys `'k0'`, …, `'k99999'`, then a function
`__probe__` that applies one contract operation to that dict:

* `py.argOf` gives the value of the last key;
* `py.extraKwargs` drops the first key, and `size` gives the length of the new dict;
* `py.bindsTo` binds every key to a `**kwargs` parameter;
* `py.dictKeysWithin` finds a key outside its one name.

Each operation reads all the dict's keys first.  The test pins each run's whole trace; a run that
overflows the native stack prints none.
-/

namespace StrataPython.ContractScaleTest

/-- The test tool that runs a program, then `__probe__`; the package's test driver builds it. -/
private meta def semProbePath : System.FilePath := ".lake" / "build" / "bin" / "semProbe"

/-- `mk()` makes the dict of the 100,000 keys, and `size(x)` is `len(x)`. -/
private meta def program : String :=
  "def mk():\n    return {f'k{i}': i for i in range(100000)}\ndef size(x):\n    return len(x)\n"

/-- How `__probe__` returns the value `%r.0` of its operation. -/
private inductive Result where
  /-- `%r.0` itself. -/
  | value
  /-- `size(%r.0)`. -/
  | size
  /-- The `bool` of the `base.Bool` `%r.0`. -/
  | bool

/-- The function `__probe__`: it calls `mk`, with the dict in `%d.0`, the empty tuple in
`%args.0` and `None` in `%none.0`, then runs `insn`, the instruction that defines `%r.0`, and
returns `%r.0` as `result` says.  An exception of a call goes to `err.0`, which returns it. -/
private meta def probeFunc (insn : String) (result : Result) : String :=
  let ok (v : String) (i : Nat) : String :=
    s!"      %ok.{i} : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value]({v})\n\
      ret(%ok.{i})\n"
  let tail := match result with
    | .value => ok "%r.0" 0
    | .size =>
      "      %sizeCell.0 : base.Ref(py.Value) = py.globalCell(\"__main__\", \"size\")\n\
      %size.0 : py.Value = base.refGet[py.Value](%sizeCell.0)\n\
      %sizeArgs.0 : py.Value = py.mkTuple(%r.0)\n\
      %sizeKw.0 : py.Value = py.mkKwargs\n\
      %n.0 : py.Value = py.call(%size.0, %sizeArgs.0, %sizeKw.0) ^err.0()\n" ++ ok "%n.0" 0
    | .bool =>
      "      branch(%r.0) ^yes.0() ^no.0()\n\
    yes.0():\n\
      %t.0 : py.Value = py.boolLit(true)\n" ++ ok "%t.0" 0 ++
      "    no.0():\n\
      %f.0 : py.Value = py.boolLit(false)\n" ++ ok "%f.0" 1
  "  func @__main__.__probe__() -> base.Except(py.Value, py.Value) {\n\
    entry.0():\n\
      %mkCell.0 : base.Ref(py.Value) = py.globalCell(\"__main__\", \"mk\")\n\
      %mk.0 : py.Value = base.refGet[py.Value](%mkCell.0)\n\
      %args.0 : py.Value = py.mkTuple()\n\
      %mkKw.0 : py.Value = py.mkKwargs\n\
      %d.0 : py.Value = py.call(%mk.0, %args.0, %mkKw.0) ^err.0()\n\
      %none.0 : py.Value = py.noneLit\n\
      " ++ insn ++ "\n" ++ tail ++
  "    err.0(%e.0 : py.Value):\n\
      %x.0 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)\n\
      ret(%x.0)\n\
  }\n"

/-- The operations, each with the line that renders `__probe__`'s result. -/
private meta def probes : List (String × String × Result × String) := [
  ("argOf", "%r.0 : py.Value = py.argOf(%args.0, %d.0, -1, \"k99999\", %none.0)", .value, "99999"),
  ("extraKwargs", "%r.0 : py.Value = py.extraKwargs(%d.0, \"k0\")", .size, "99999"),
  ("bindsTo", "%r.0 : base.Bool = py.bindsTo(%args.0, %d.0, 0, true, \"k0\")", .bool, "True"),
  ("dictKeysWithin", "%r.0 : base.Bool = py.dictKeysWithin(%d.0, \"k0\")", .bool, "False")]

/-- The trace of a run whose `__probe__` gives the rendered result `r`. -/
private meta def trace (r : String) : String :=
  "--- stdout 0\n\n--- outcome\nok\n--- globals\n__doc__ = None\n__name__ = '__main__'\n\
    mk = <function object>\nsize = <function object>\n--- result __main__.__probe__\n" ++ r ++ "\n"

-- `semProbe` parses the program with Python, so the test needs it, as the other tests do.
#eval StrataPython.withPython fun python => do
  IO.FS.withTempDir fun dir => do
    let pyFile := dir / "keys.py"
    IO.FS.writeFile pyFile program
    for (name, insn, result, expected) in probes do
      let funcFile := dir / s!"{name}.dyn"
      IO.FS.writeFile funcFile (probeFunc insn result)
      let r ← IO.Process.output {
        cmd := semProbePath.toString, args := #[pyFile.toString, funcFile.toString]
        env := #[("PYTHON", some python.toString), ("LEAN_STACK_SIZE_KB", some "8192")] }
      unless r.exitCode == 0 && r.stdout == trace expected do
        throw <| .userError s!"ContractScaleTest: the {name} run failed (exit {r.exitCode}):\n\
          {r.stdout}{r.stderr}"

end StrataPython.ContractScaleTest
