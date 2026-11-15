/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDDM.Ion
import StrataPython.ReadPython
import StrataPython.Dyn.Translate
import StrataDyn.DDM
import StrataDyn.DDMRead
import StrataPython.Dyn.Sem.Run

/-! # `semProbe`: a Python program's run, then a function added to its module

`semProbe FILE.py FUNC` translates the Python program `FILE.py` as module `__main__`, adds the IR
function `@__main__.__probe__` of the file `FUNC` to its module, runs the module body with the
Python semantics, then `__probe__`, and prints the trace (`StrataPython.Dyn.Sem.runModuleThen`).
`__probe__` takes no parameters and returns a `base.Except(py.Value, py.Value)`.  So a test can run
instructions that the translator never emits, such as `py.argOf`, natively, with a
small native stack (`LEAN_STACK_SIZE_KB`).  `PYTHON` selects the interpreter that parses `FILE.py`
(default `python3`).  Exit status: 0 if it ran, 1 if the translator rejects `FILE.py` or the module
with `__probe__` doesn't read, 2 if `FILE.py` doesn't parse or the arguments are wrong.  A test
tool, not a user tool. -/

open Strata.Dyn StrataPython.Dyn

/-- Run `pyFile`, then the function `__probe__` of `funcFile`, and print the trace. -/
def probe (pyFile funcFile : String) : IO UInt32 := do
  let pythonCmd := (← IO.getEnv "PYTHON").getD "python3"
  let parsed ← IO.FS.withTempFile fun _ dialectFile => do
    IO.FS.writeBinFile dialectFile StrataPython.Python.toIon
    (StrataPython.pythonToStrata dialectFile pyFile pythonCmd).toBaseIO
  let stmts ← match parsed with
    | .ok s => pure s
    | .error m => IO.eprintln s!"semProbe: {pyFile}: {m}"; return 2
  let r := PyTranslate.translate "__main__" stmts
  unless r.ok do
    IO.eprintln s!"semProbe: the translator rejects {pyFile}"
    return 1
  let text := (r.module.format {}).trimAsciiEnd.toString
  let some pre := text.dropSuffix? "}" | IO.eprintln "semProbe: a module text without '}'"; return 1
  let func ← IO.FS.readFile funcFile
  match ← Module.read Py.env (pre.toString ++ func ++ "}\n") "probe.dyn" with
  | .error e => IO.eprintln s!"semProbe: the module with __probe__ doesn't read: {e}"; return 1
  | .ok m =>
    IO.print (StrataPython.Dyn.Sem.runModuleThen m (.str (.str .base "__main__") "<module>")
      "__main__" [.str (.str .base "__main__") "__probe__"])
    return 0

public def main (args : List String) : IO UInt32 := do
  match args with
  | [pyFile, funcFile] => probe pyFile funcFile
  | _ => IO.eprintln "usage: semProbe FILE.py FUNC"; return 2
