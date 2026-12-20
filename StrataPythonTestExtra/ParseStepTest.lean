/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Util.SemDiff

/-! # The parse step writes every int exactly and refuses only trees it can't write

`python -m strata_python.gen py_to_strata` writes a program's syntax tree as an Ion file. This test
runs `pydyn run`, which calls it, on programs that the parse step must get right, and pins each
trace and CPython 3.12's; the two are the same, except where the semantics stops with a gap after
CPython's output:

* int literals of many bit lengths, each compared in the program with the same number computed by
  `**`: the Ion C extension's writer garbles some lengths above 240 bits, so the parse step must
  write this tree with the pure-Python writer;
* int literals of the lengths from 64 to 488 bits that the C writer writes right, in several
  places of a program, whose tree the parse step must write with the C writer;
* a hexadecimal literal of 4,301 decimal digits, which the C writer can't write at all (the run
  stops with a gap at its global, whose `repr` CPython refuses);
* a sum of 600 terms and an `if`/`elif` chain of 400 arms, deeper than the C writer's container
  limit;
* a sum of 3,000 terms, too deep for the main thread's recursion limit, which the parse step
  converts in its thread with a deep stack.

A sum of 6,000 terms, which CPython runs, is deeper than the parse step can write: `pydyn run`
must refuse it with the parse step's message, never run it. A program run from a directory that
holds its own `warnings.py` and `threading.py` must run as it is, even when `PYTHONPATH` has an
empty entry: the parse step must import the standard modules, not the program's. Under a limit on
the address space too low for the deep thread's stack, the parse step must still write a shallow
program as it does without the limit, refuse a sum of 6,000 terms with its exit code, and report
a file of 150,000 lines, which needs more memory than the limit leaves, as out of memory, not as
nested too deeply. With a recursion limit of 5,000, or as under a Python before 3.12, it must
refuse a sum of 3,000 terms. It must also refuse 20,000 nested `not`s, on which CPython's parser
raises a `MemoryError`.

The test also pins a known difference: `python FILE` refuses an f-string whose replacement field
with `=` spans lines (CPython's file reader raises `SystemError`), but the parse step, which
compiles the file's bytes, accepts it, and `pydyn run` runs it. Needs the compiled `pydyn`.
-/

namespace StrataPython.ParseStepTest

open StrataPython (withPython)

/-- The bit lengths of the literals: every length up to 80, the lengths around the C writer's
first four runs of wrong lengths (241 to 248, 489 to 496, 737 to 744, 985 to 992), and every
100th length up to 4,400. -/
private meta def sizes : List Nat :=
  (List.range 80).map (· + 1) ++ (List.range 31).map (· + 230) ++ (List.range 21).map (· + 480) ++
    (List.range 21).map (· + 730) ++ (List.range 21).map (· + 980) ++
    (List.range 34).map (fun i => 1100 + 100 * i)

/-- `n` as a Python hexadecimal literal. -/
private meta def hexLit (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- For each length `k` of `ks`, `2**k - 1` and `-(2**(k-1))` as literals, each printed with `k` if
it differs from the number `**` computes. -/
private meta def intChecks (ks : List Nat) : String := String.join <| ks.map fun k =>
  s!"if {hexLit (2 ^ k - 1)} != 2**{k} - 1:\n    print('pos', {k})\n\
    if -{hexLit (2 ^ (k - 1))} != -(2**{k - 1}):\n    print('neg', {k})\n"

/-- The literals of every length of `sizes`. -/
private meta def bigInts : String := intChecks sizes

/-- The bit lengths from 64 to 488 that the C writer writes right: 64 to 240 and 249 to 488. -/
private meta def rightSizes : List Nat :=
  (List.range 177).map (· + 64) ++ (List.range 240).map (· + 249)

/-- The literals of every length of `rightSizes`, and literals of those lengths in a default, a
keyword-only default, a list, a tuple and a lambda's default. -/
private meta def rightInts : String := intChecks rightSizes ++
  s!"def f(a={hexLit (2 ^ 200 - 1)}, *, b=-{hexLit (2 ^ 300)}):\n    \
    return [a, (b, (lambda c={hexLit (2 ^ 400 - 1)}: c)())]\n\
    if f() != [2**200 - 1, (-(2**300), 2**400 - 1)]:\n    print('places')\ndel f\n"

/-- A script, run as `writer.py DIALECT FILE`, that prints the writers that `program_bytes` calls
on the tree of the program `FILE`, `C` or `Python`, and `exact` if its bytes are the pure-Python
writer's. -/
private meta def writerCheck : String :=
  "import sys\nfrom pathlib import Path\nimport amazon.ion.simpleion as ion\n\
    from strata_python import pythonast\nfrom strata_python.gen import python_dialect\n\
    dialect, src = sys.argv[1:]\n\
    (_, p) = pythonast.Parser(python_dialect(dialect)).parse_module(Path(src).read_bytes(), \
    Path(src))\n\
    exact = pythonast.python_writer_bytes(p.to_ion())\n\
    writers = []\n\
    def spy(name, write):\n    \
    def run(v, *args, **kwargs):\n        \
    if isinstance(v, list):\n            writers.append(name)\n        \
    return write(v, *args, **kwargs)\n    return run\n\
    ion.dumps, ion.dump_python = spy('C', ion.dumps), spy('Python', ion.dump_python)\n\
    data = pythonast.program_bytes(p)\n\
    print(' '.join(writers + (['exact'] if data == exact else [])))\n"

/-- The trace of a run that prints `out` and ends with the globals `globals`, each a line. -/
private meta def okTrace (out : String) (globals : List String) : String :=
  s!"--- stdout {out.length}\n{out}\n--- outcome\nok\n--- globals\n__doc__ = None\n\
    __name__ = '__main__'\n" ++ String.join (globals.map (· ++ "\n"))

/-- A program whose run must give the same trace as CPython's. -/
private meta def same (name src trace : String) : String × String × String × String :=
  (name, src, trace, trace)

/-- `print(1 + 1 + ... + 1)` with `n` terms. -/
private meta def sum (n : Nat) : String :=
  s!"print({" + ".intercalate (List.replicate n "1")})\n"

/-- The programs that must run, each with CPython's trace and then the pinned trace of
`pydyn run`. -/
private meta def runs : List (String × String × String × String) := [
  same "bigInts" bigInts (okTrace "" []),
  same "rightInts" rightInts (okTrace "" []),
  ("hex4301", s!"x = {hexLit (2 ^ 14288 - 1)}\nprint(x == 2**14288 - 1)\n",
    okTrace "True\n" ["x = <no render: ValueError>"],
    okTrace "True\n" ["--- gap the repr of an int with too many digits"]),
  same "sum600" (sum 600) (okTrace "600\n" []),
  same "sum3000" (sum 3000) (okTrace "3000\n" []),
  same "elif400" ("x = 399\nif x == 0:\n    y = 0\n" ++
      String.join ((List.range 399).map fun i => s!"elif x == {i + 1}:\n    y = {i + 1}\n") ++
      "print(y)\n")
    (okTrace "399\n" ["x = 399", "y = 399"])]

/-- A script, run as `old_python.py DIALECT FILE OUT`, that runs the parse step on `FILE` as under
a Python before 3.12, which has no deep thread. -/
private meta def oldPythonRun : String :=
  "import sys\nfrom strata_python import gen\ngen.deep_thread_supported = False\n\
    dialect, src, out = sys.argv[1:]\n\
    sys.argv = ['gen', '-q', 'py_to_strata', '--dialect', dialect, src, out]\ngen.main()\n"

/-- What `pydyn run` prints on its standard error for the program too deep to convert, with the
program's path written as `FILE`. -/
private meta def deepRefusal : String :=
  "pydyn run: FILE: the program is nested too deeply to parse\n"

/-- A module of the current directory, named like a standard module that the parse step imports:
it says that it ran and stops the process. -/
private meta def shadowModule (name : String) : String :=
  s!"import sys\nsys.stderr.write('the program\\'s own {name}.py ran in the parse step\\n')\n\
    raise SystemExit(0)\n"

/-- An f-string whose replacement field with `=` spans lines. -/
private meta def splitField : String := "x = 1\nprint(f\"\"\"{x=!r\n}\"\"\")\n"

#eval show IO Unit from withPython fun pythonCmd => do
  unless ← SemDiff.pydynPath.pathExists do
    throw <| .userError s!"{SemDiff.pydynPath} is missing: build it with `lake build pydyn`"
  IO.FS.withTempDir fun tmp => do
    let mut failures : Array String := #[]
    for (name, src, cpython, ours) in runs do
      let file := tmp / s!"{name}.py"
      IO.FS.writeFile file src
      let theirs ← SemDiff.cpythonTrace pythonCmd file
      unless theirs == cpython do
        failures := failures.push s!"{name}: CPython's trace isn't the pinned one: {theirs.quote}"
      let r ← IO.Process.output { cmd := SemDiff.pydynPath.toString, args := #["run", file.toString] }
      unless r.exitCode == 0 && r.stdout == ours do
        failures := failures.push s!"{name}: exit {r.exitCode}: {(r.stdout ++ r.stderr).quote}"
    let file := tmp / "sum6000.py"
    IO.FS.writeFile file (sum 6000)
    let r ← IO.Process.output { cmd := SemDiff.pydynPath.toString, args := #["run", file.toString] }
    let err := r.stderr.replace file.toString "FILE"
    unless r.exitCode == 2 && r.stdout.isEmpty && err == deepRefusal do
      failures := failures.push s!"sum6000: exit {r.exitCode}: {(r.stdout ++ err).quote}"
    -- Modules of the current directory don't replace the parse step's standard ones.
    let shadow := tmp / "shadow"
    IO.FS.createDirAll shadow
    for name in ["warnings", "threading"] do
      IO.FS.writeFile (shadow / s!"{name}.py") (shadowModule name)
    let file := shadow / "hello.py"
    IO.FS.writeFile file "print('hello')\n"
    -- Python reads an empty entry of `PYTHONPATH` as the current directory.
    let pythonPath := ((← IO.getEnv "PYTHONPATH").getD "") ++ ":"
    let pydyn := (← IO.currentDir) / SemDiff.pydynPath
    let r ← IO.Process.output {
      cmd := pydyn.toString, args := #["run", file.toString], cwd := shadow
      env := #[("PYTHONPATH", some pythonPath)] }
    unless r.exitCode == 0 && r.stdout == okTrace "hello\n" [] do
      failures := failures.push s!"shadow: exit {r.exitCode}: {(r.stdout ++ r.stderr).quote}"
    -- The known difference: `python FILE` refuses the split field, and `pydyn run` runs it.
    let file := tmp / "splitField.py"
    IO.FS.writeFile file splitField
    let py ← IO.Process.output { cmd := pythonCmd.toString, args := #[file.toString] }
    unless py.exitCode == 1 &&
        py.stderr == "SystemError: Negative size passed to PyUnicode_New\n" do
      failures := failures.push s!"splitField: python FILE: exit {py.exitCode}: {py.stderr.quote}"
    let r ← IO.Process.output { cmd := SemDiff.pydynPath.toString, args := #["run", file.toString] }
    unless r.exitCode == 0 && r.stdout == okTrace "x=1\n" ["x = 1"] do
      failures := failures.push s!"splitField: exit {r.exitCode}: {(r.stdout ++ r.stderr).quote}"
    -- Under a limit on the address space too low for the deep thread's stack, the parse step
    -- writes a shallow program as it does without the limit, and refuses a deep one with its
    -- exit code, writing nothing. Under a recursion limit no higher than the main thread's, it
    -- has no deep thread to retry in, and refuses a program too deep for the main thread. A program
    -- nested more deeply than CPython's parser takes is refused too.
    let dialect := "Python/strata-python/dialects/Python.dialect.st.ion"
    let parseStep (limit : String) (opts : Array String) (file out : System.FilePath) :=
      IO.Process.output {
        cmd := "sh", args := #["-c", limit ++ "exec \"$@\"", "sh", pythonCmd.toString, "-P", "-m",
          "strata_python.gen", "-q"] ++ opts ++ #["py_to_strata", "--dialect", dialect,
          file.toString, out.toString] }
    let low := "ulimit -v 400000 && "
    let tooDeep := "the program is nested too deeply to parse\n"
    for (name, src, limit, opts, code, err) in [
        ("lowMemShallow", "print(1)\n", low, #[], 0, ""),
        ("lowMemDeep", sum 6000, low, #[], 101, tooDeep),
        ("limit5000", sum 3000, "", #["--recursion-limit", "5000"], 101, tooDeep),
        ("deepNot", s!"x = {String.join (List.replicate 20000 "not ")}1\n", "", #[], 101,
          tooDeep)] do
      let file := tmp / s!"{name}.py"
      IO.FS.writeFile file src
      let out := tmp / s!"{name}.ion"
      let r ← parseStep limit opts file out
      let mut wrote ← out.pathExists
      if code == 0 && wrote then
        let free ← parseStep "" #[] file (tmp / s!"{name}.free.ion")
        wrote := free.exitCode == 0 &&
          (← IO.FS.readBinFile out) == (← IO.FS.readBinFile (tmp / s!"{name}.free.ion"))
      unless r.exitCode == code && r.stderr == err && wrote == (code == 0) do
        failures := failures.push s!"{name}: exit {r.exitCode}: {(r.stdout ++ r.stderr).quote}"
    -- A program that runs out of memory is not reported as nested too deeply. Under some limits,
    -- CPython reports running out of memory as a `SystemError` of `compile`.
    let file := tmp / "lowMemFlat.py"
    IO.FS.writeFile file <| String.join <| (List.range 150000).map fun i =>
      s!"x{i} = [{i}, 's{i}', {i}.5]\n"
    let r ← parseStep low #[] file (tmp / "lowMemFlat.ion")
    let has (part : String) := (r.stderr.splitOn part).length > 1
    unless r.exitCode == 1 && (has "MemoryError" || has "SystemError") &&
        !has "nested too deeply" &&
        !(← (tmp / "lowMemFlat.ion").pathExists) do
      failures := failures.push s!"lowMemFlat: exit {r.exitCode}: {(r.stdout ++ r.stderr).quote}"
    -- `program_bytes` writes a tree with the C writer when that writer writes each int of `2**63`
    -- or more in it exactly, and with the pure-Python writer otherwise.
    let check := tmp / "writer.py"
    IO.FS.writeFile check writerCheck
    for (name, writers) in [("bigInts", "Python exact"), ("rightInts", "C exact")] do
      let file := tmp / s!"{name}.py"
      let w ← IO.Process.output {
        cmd := pythonCmd.toString, args := #["-P", check.toString, dialect, file.toString] }
      unless w.exitCode == 0 && w.stdout == writers ++ "\n" do
        failures := failures.push
          s!"{name}: writers: exit {w.exitCode}: {(w.stdout ++ w.stderr).quote}"
    -- Under a Python before 3.12, only the recursion limit bounds the compiler's recursion, so the
    -- parse step has no deep thread, and refuses a program too deep for the main thread.
    let script := tmp / "old_python.py"
    IO.FS.writeFile script oldPythonRun
    let file := tmp / "oldPython.py"
    IO.FS.writeFile file (sum 3000)
    let out := tmp / "oldPython.ion"
    let r ← IO.Process.output {
      cmd := pythonCmd.toString, args := #["-P", script.toString, dialect, file.toString,
        out.toString] }
    unless r.exitCode == 101 && r.stderr == tooDeep && !(← out.pathExists) do
      failures := failures.push s!"oldPython: exit {r.exitCode}: {(r.stdout ++ r.stderr).quote}"
    let total := runs.length + 11
    IO.println s!"ParseStepTest: {total - failures.size}/{total} as pinned"
    unless failures.isEmpty do
      for f in failures do IO.println f
      throw <| .userError s!"ParseStepTest: {failures.size} failure(s)"

end StrataPython.ParseStepTest
