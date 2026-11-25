/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.SemDiff
meta import StrataPythonTest.Util.Python

/-! # Two runs of the CPython tracer at once don't share a run folder

`StrataPythonTest/Dyn/trace.py` runs each program in a folder named by the program's real path, so
that two checkouts that trace the same program at the same time use two folders. The CPython
oracle's runner (`StrataPythonTest/cpython_oracle/runner_dyn.py`) gives the two traced runs of each
call a temporary directory of their own as the tracer's root, so that two of its calls on one
program never share a folder, even in one checkout. The first two tests trace a program that, when
`PYTHONHASHSEED` is set, waits until a second run has started, so that the two runs overlap, and its
global `both` says whether they did:
- the copies of the tracer (with the `pyhard` module that it imports) in two package roots trace the
  same program, at the same path inside each root, at once, with one trace root
  (`STRATA_TRACE_ROOT`) that the test makes; both give the trace, and the trace root holds only
  their two lock files afterwards;
- two calls of the runner's `cpython_side` on one program, at once, each give its two traces, and
  the trace root in their environment stays empty, since the runner gives each call's traced runs a
  root of their own.
The third test checks that the runner's two traced runs of one program run in the same folder: they
give the same trace for a program that reads the folder's parent, which the trace shows. The fourth
checks that the runner skips at once when its own interpreter is older than Python 3.10. The fifth
checks that the tracer traces a program in a checkout whose path holds a byte that isn't valid
UTF-8, where the file system takes such a name. The sixth checks the lock that keeps two runs of the
same file in the same trace root apart: while a first run holds its folder, a second one stops at
once with "another run of", and the first one still gives its trace. The seventh checks that, when
the runner kills a traced run at its time limit, it removes what the run left, a read-only folder
included: the runner reports the time-out, the traced run reached its loop, and neither the runner's
temporary directories (`TMPDIR`) nor the trace root in its environment hold anything afterwards. The
eighth checks that the runner still reports the time-out when it can't remove what the killed run
left: the test makes `os.rmdir` fail on the run's folder in the runner's process, as it fails when a
process that the run started keeps writing there, and checks that the traced run reached its loop
and that its folder stayed in the runner's temporary directory. It also makes `os.rmdir` fail on the
plain run's working directory, and checks that the runner still reports the time-out and that the
directory stayed. When the runner kills the traced run of the seventh or eighth test before it
reaches its loop, the test runs again with a longer time limit.
The tests need CPython 3.12, and `SKIP_PYTHON_TESTS=1` skips them.
-/

namespace StrataPython.TraceFolderTest

/-- A program that, when `PYTHONHASHSEED` is set, writes a marker in `<markers>/<seed>` and waits,
for at most 30 s, until a second run has written one too. -/
meta def twin (markers : System.FilePath) : String := s!"import os, time


def wait(markers):
    seed = os.environ.get(\"PYTHONHASHSEED\")
    if seed is None:
        return True
    d = os.path.join(markers, seed)
    os.makedirs(d, exist_ok=True)
    open(os.path.join(d, str(os.getpid())), \"w\").close()
    end = time.monotonic() + 30
    while len(os.listdir(d)) < 2 and time.monotonic() < end:
        time.sleep(0.01)
    return len(os.listdir(d)) >= 2


both = wait({repr markers.toString})
"

/-- The trace of `twin` when the other run started in time. It imports `os`, which reaches the
interpreter's runtime, so the trace is cut at the program's end. -/
meta def twinTrace : String := "--- stdout 0

--- outcome
ok
--- globals
__doc__ = None
__name__ = '__main__'
both = True
os = <module object>
time = <module object>
wait = <function object>
--- teardown after 0
"

/-- A program that writes the file `<markers>/started`, then waits, for at most 30 s, until the
file `<markers>/go` exists. -/
meta def held (markers : System.FilePath) : String := s!"import os, time


def hold(markers):
    open(os.path.join(markers, \"started\"), \"w\").close()
    end = time.monotonic() + 30
    while not os.path.exists(os.path.join(markers, \"go\")) and time.monotonic() < end:
        time.sleep(0.01)
    return os.path.exists(os.path.join(markers, \"go\"))


went = hold({repr markers.toString})
"

/-- The trace of `held` when `go` came in time. -/
meta def heldTrace : String := "--- stdout 0

--- outcome
ok
--- globals
__doc__ = None
__name__ = '__main__'
hold = <function object>
os = <module object>
time = <module object>
went = True
--- teardown after 0
"

/-- The time limits, in seconds, of the runner's runs in the tests where the runner kills a traced
run. When the runner kills the run before the program reaches its loop, as on a loaded machine, the
test runs again with the next limit, so that it waits long only when the machine is slow. -/
meta def killLimits : List Nat := [2, 10, 30, 90]

/-- Runs `part` with each limit of `killLimits` in turn, until `part limit` gives `true`, i.e. until
its traced run reached the program's loop before the runner killed it. Fails when the run `what`
didn't reach its loop with any of the limits. -/
meta def withKillLimits (what : String) (part : Nat → IO Bool) : IO Unit := do
  for limit in killLimits do
    if ← part limit then return
  throw <| .userError s!"TraceFolderTest: {what} never reached its loop, with time limits of \
    {killLimits} s"

/-- A Python program that runs the runner on the program `<stem>.py` in the folder given as its
argument, with the time limit `limit`, in a process whose `os.rmdir` fails on the folders whose
names start with `name`, and prints the runner's result. -/
meta def rmdirFailingDriver (stem name : String) (limit : Nat) : String :=
  s!"import errno, os, pathlib, sys\n\
    sys.path.insert(0, 'StrataPythonTest/cpython_oracle')\n\
    import runner_dyn\n\
    rmdir = os.rmdir\n\
    def failing_rmdir(path, *args, **kwargs):\n\
    \x20   if os.path.basename(os.fspath(path)).startswith('{name}'):\n\
    \x20       raise OSError(errno.ENOTEMPTY, 'Directory not empty', path)\n\
    \x20   return rmdir(path, *args, **kwargs)\n\
    os.rmdir = failing_rmdir\n\
    print(runner_dyn.cpython_side(\{'stem': '{stem}'}, pathlib.Path(sys.argv[1]),\n\
    \x20   sys.executable, '', {limit}))\n"

/-- Runs each action in its own thread, all at once, and gives their results in order. -/
meta def atOnce {α : Type} (actions : Array (IO α)) : IO (Array α) := do
  let tasks ← actions.mapM (IO.asTask · (prio := .dedicated))
  tasks.mapM fun t => do IO.ofExcept (← IO.wait t)

/-- Waits, for at most 30 s, until the file `file` exists. -/
meta def waitFor (file : System.FilePath) : IO Unit := do
  for _ in [0:3000] do
    if ← file.pathExists then return
    IO.sleep 10
  throw <| .userError s!"TraceFolderTest: {file} didn't appear within 30 s"

meta def runTest : IO Unit := do
  if let some skip ← IO.getEnv "SKIP_PYTHON_TESTS" then
    if !skip.isEmpty then return
  let python ← StrataPython.findPython3 (minVersion := 12) (maxVersion := 12)
  let script ← IO.FS.readFile SemDiff.traceScript
  -- The tracer imports the `pyhard` module from its package's root.
  let pyhard : System.FilePath := "Python" / "pyhard" / "pyhard.py"
  let pyhardText ← IO.FS.readFile pyhard
  -- Two checkouts: the same program at the same path inside two package roots, traced at once.
  IO.FS.withTempDir fun dir => do
    let root := dir / "root"
    let runs := #["a", "b"].map fun c => do
      let pkg := dir / c
      IO.FS.createDirAll (pkg / "StrataPythonTest" / "Dyn")
      IO.FS.writeFile (pkg / SemDiff.traceScript) script
      IO.FS.createDirAll (pkg / "Python" / "pyhard")
      IO.FS.writeFile (pkg / pyhard) pyhardText
      IO.FS.createDirAll (pkg / "prog")
      IO.FS.writeFile (pkg / "prog" / "twin.py") (twin (dir / "markers"))
      IO.Process.output {
        cmd := python.toString
        args := #[(pkg / SemDiff.traceScript).toString, (pkg / "prog" / "twin.py").toString]
        env := #[("PYTHONHASHSEED", some "0"), ("STRATA_TRACE_ROOT", some root.toString)] }
    let rs ← atOnce runs
    unless rs.all fun r => r.exitCode == 0 && r.stdout == twinTrace do
      let shown := rs.toList.map fun r => s!"exit {r.exitCode}:\n{r.stdout}{r.stderr}"
      throw <| .userError s!"TraceFolderTest: the two checkouts' runs gave wrong traces:\n\
        {"\n".intercalate shown}"
    let left ← root.readDir
    unless left.size == 2 && left.all (·.fileName.endsWith ".lock") do
      throw <| .userError s!"TraceFolderTest: the trace root holds {left.map (·.fileName)}"
  -- The oracle's runner: two runs of one program, at once, in one checkout.
  IO.FS.withTempDir fun dir => do
    let root := dir / "root"
    IO.FS.createDirAll root
    IO.FS.writeFile (dir / "twin.py") (twin (dir / "markers"))
    let driver := "import concurrent.futures as cf, pathlib, sys\n\
      sys.path.insert(0, 'StrataPythonTest/cpython_oracle')\n\
      import runner_dyn\n\
      gen = pathlib.Path(sys.argv[1])\n\
      with cf.ThreadPoolExecutor(2) as ex:\n\
      \x20   rs = list(ex.map(lambda _: runner_dyn.cpython_side(\n\
      \x20       {'stem': 'twin'}, gen, sys.executable, '', 120), range(2)))\n\
      for r in rs:\n\
      \x20   for t in r.get('traces', [f\"error: {r}\\n\"]):\n\
      \x20       sys.stdout.write('=== trace\\n' + t)\n"
    let r ← IO.Process.output {
      cmd := python.toString, args := #["-c", driver, dir.toString]
      env := #[("PYTHONHASHSEED", none), ("STRATA_TRACE_ROOT", some root.toString)] }
    let want := String.join (List.replicate 4 ("=== trace\n" ++ twinTrace))
    unless r.exitCode == 0 && r.stdout == want do
      throw <| .userError s!"TraceFolderTest: the runner's runs gave wrong traces \
        (exit {r.exitCode}):\n{r.stdout}{r.stderr}"
    unless (← root.readDir).isEmpty do
      throw <| .userError s!"TraceFolderTest: the runner's runs used the trace root they were given"
  -- The runner's two traced runs of one program run in the same folder, so that the folder's path
  -- doesn't make their traces differ. The program reads the folder's parent, which the trace
  -- doesn't mask.
  IO.FS.withTempDir fun dir => do
    let tmp := dir / "tmp"
    IO.FS.createDirAll tmp
    IO.FS.writeFile (dir / "where.py") "import os\nparent = os.path.dirname(os.getcwd())\n"
    let driver := "import os, pathlib, re, sys, tempfile\n\
      sys.path.insert(0, 'StrataPythonTest/cpython_oracle')\n\
      import runner_dyn\n\
      r = runner_dyn.cpython_side({'stem': 'where'}, pathlib.Path(sys.argv[1]),\n\
      \x20   sys.executable, '', 120)\n\
      ts = r.get('traces', [f\"error: {r}\\n\"] * 2)\n\
      print('same' if ts[0] == ts[1] else 'different')\n\
      t = ts[0].replace(os.path.realpath(tempfile.gettempdir()), '<tmp>')\n\
      sys.stdout.write(re.sub(r'oracle-dyn-cwd\\.\\w+', 'oracle-dyn-cwd.X', t))\n"
    let r ← IO.Process.output {
      cmd := python.toString, args := #["-c", driver, dir.toString]
      env := #[("PYTHONHASHSEED", none), ("TMPDIR", some tmp.toString)] }
    let want := "same\n--- stdout 0\n\n--- outcome\nok\n--- globals\n__doc__ = None\n\
      __name__ = '__main__'\nos = <module object>\nparent = '<tmp>/oracle-dyn-cwd.X'\n\
      --- teardown after 0\n"
    unless r.exitCode == 0 && r.stdout == want do
      throw <| .userError s!"TraceFolderTest: the runner's two traced runs of one program gave \
        (exit {r.exitCode}):\n{r.stdout}{r.stderr}"
  -- The runner skips at once (exit 3) when its own interpreter is older than 3.10, whose
  -- `tempfile.TemporaryDirectory` it needs. The driver makes the runner's next step fail, so that
  -- a runner without the check doesn't go on.
  IO.FS.withTempDir fun dir => do
    let driver := "import sys\n\
      sys.path.insert(0, 'StrataPythonTest/cpython_oracle')\n\
      import runner_dyn\n\
      runner_dyn.run = lambda *args, **kwargs: sys.exit('the runner went on')\n\
      sys.version_info = (3, 9, 25, 'final', 0)\n\
      print(runner_dyn.main(['runner_dyn.py', '--build', sys.argv[1]]))\n"
    let r ← IO.Process.output {
      cmd := python.toString, args := #["-c", driver, (dir / "build").toString] }
    unless r.exitCode == 0 && r.stdout == "3\n" &&
        r.stderr == "SKIP: runner_dyn.py needs Python 3.10 or later, not 3.9\n" do
      throw <| .userError s!"TraceFolderTest: the runner under Python 3.9 gave \
        (exit {r.exitCode}):\n{r.stdout}{r.stderr}"
  -- A checkout whose path holds a byte that isn't valid UTF-8. A Lean string can't hold that path,
  -- and Lean can't remove a folder with that name, so a Python driver makes the checkout in a
  -- temporary directory of its own, traces a program there, and removes the directory. A file
  -- system that takes only names that are valid UTF-8 (APFS and HFS+ on macOS) refuses the folder
  -- with EILSEQ; no checkout there has such a path, so the driver prints `skip` instead.
  let nonUtf8Ran ← IO.FS.withTempDir fun dir => do
    let driver := "import errno, os, shutil, subprocess, sys, tempfile\n\
      with tempfile.TemporaryDirectory() as tmp:\n\
      \x20   pkg = os.path.join(tmp, os.fsdecode(b'co\\xff'))\n\
      \x20   try:\n\
      \x20       os.mkdir(pkg)\n\
      \x20   except OSError as e:\n\
      \x20       if e.errno != errno.EILSEQ:\n\
      \x20           raise\n\
      \x20       print('skip')\n\
      \x20       sys.exit(0)\n\
      \x20   dyn = os.path.join(pkg, 'StrataPythonTest', 'Dyn')\n\
      \x20   pyhard = os.path.join(pkg, 'Python', 'pyhard')\n\
      \x20   os.makedirs(dyn)\n\
      \x20   shutil.copy('StrataPythonTest/Dyn/trace.py', dyn)\n\
      \x20   os.makedirs(pyhard)\n\
      \x20   shutil.copy('Python/pyhard/pyhard.py', pyhard)\n\
      \x20   with open(os.path.join(pkg, 'p.py'), 'w') as f:\n\
      \x20       f.write('x = 1\\n')\n\
      \x20   r = subprocess.run([sys.executable, os.path.join(dyn, 'trace.py'),\n\
      \x20       os.path.join(pkg, 'p.py')], capture_output=True)\n\
      sys.stdout.buffer.write(b'exit %d\\n' % r.returncode + r.stdout + r.stderr)\n"
    let r ← IO.Process.output {
      cmd := python.toString, args := #["-c", driver]
      env := #[("STRATA_TRACE_ROOT", some (dir / "root").toString)] }
    let want := "exit 0\n--- stdout 0\n\n--- outcome\nok\n--- globals\n__doc__ = None\n\
      __name__ = '__main__'\nx = 1\n"
    unless r.exitCode == 0 && (r.stdout == want || r.stdout == "skip\n") do
      throw <| .userError s!"TraceFolderTest: the run in a checkout whose path isn't valid UTF-8 \
        gave (exit {r.exitCode}):\n{r.stdout}{r.stderr}"
    return r.stdout == want
  -- The lock: a second run of the same file in the same trace root, while the first one runs.
  IO.FS.withTempDir fun dir => do
    let markers := dir / "markers"
    IO.FS.createDirAll markers
    IO.FS.writeFile (dir / "held.py") (held markers)
    let run : IO.Process.SpawnArgs := {
      cmd := python.toString, args := #[SemDiff.traceScript.toString, (dir / "held.py").toString]
      env := #[("STRATA_TRACE_ROOT", some (dir / "root").toString)]
      stdout := .piped, stderr := .piped }
    let first ← IO.Process.spawn run
    waitFor (markers / "started")
    let second ← IO.Process.output run
    IO.FS.writeFile (markers / "go") ""
    let out ← first.stdout.readToEnd
    let err ← first.stderr.readToEnd
    let code ← first.wait
    unless second.exitCode == 1 && (second.stderr.splitOn "trace.py: another run of").length > 1 do
      throw <| .userError s!"TraceFolderTest: a second run of the same file exited \
        {second.exitCode}:\n{second.stdout}{second.stderr}"
    unless code == 0 && out == heldTrace do
      throw <| .userError s!"TraceFolderTest: the first run gave a wrong trace (exit {code}):\n\
        {out}{err}"
  -- The runner kills a traced run at its time limit and removes what it left.
  withKillLimits "the runner's traced run" fun limit => IO.FS.withTempDir fun dir => do
    let tmp := dir / "tmp"
    let root := dir / "root"
    IO.FS.createDirAll tmp
    IO.FS.createDirAll root
    IO.FS.writeFile (dir / "stuck.py") s!"import os\n\
      os.mkdir(\"ro\")\n\
      open(\"ro/f\", \"w\").close()\n\
      os.chmod(\"ro\", 0o555)\n\
      if os.environ.get(\"PYTHONHASHSEED\") is not None:\n\
      \x20   open({repr (dir / "looping").toString}, \"w\").close()\n\
      \x20   while True:\n\
      \x20       pass\n"
    let driver := s!"import pathlib, sys\n\
      sys.path.insert(0, 'StrataPythonTest/cpython_oracle')\n\
      import runner_dyn\n\
      print(runner_dyn.cpython_side(\{'stem': 'stuck'}, pathlib.Path(sys.argv[1]),\n\
      \x20   sys.executable, '', {limit}))\n"
    let r ← IO.Process.output {
      cmd := python.toString, args := #["-c", driver, dir.toString]
      env := #[("PYTHONHASHSEED", none), ("TMPDIR", some tmp.toString),
        ("STRATA_TRACE_ROOT", some root.toString)] }
    let want := "{'stem': 'stuck', 'error': 'the generated program timed out under CPython'}\n"
    unless r.exitCode == 0 && r.stdout == want do
      throw <| .userError s!"TraceFolderTest: the runner's killed run gave (exit {r.exitCode}):\n\
        {r.stdout}{r.stderr}"
    let left := (← tmp.readDir) ++ (← root.readDir)
    unless left.isEmpty do
      -- What the run left may be read-only, which `withTempDir` can't remove.
      discard <| IO.Process.output { cmd := "chmod", args := #["-R", "u+rwX", dir.toString] }
      throw <| .userError s!"TraceFolderTest: the runner's killed run left {left.map (·.path)}"
    (dir / "looping").pathExists
  -- The runner still reports the time-out when it can't remove what the killed run left.
  withKillLimits "the traced run that the runner can't clean up" fun limit =>
      IO.FS.withTempDir fun dir => do
    let tmp := dir / "tmp"
    IO.FS.createDirAll tmp
    IO.FS.writeFile (dir / "kept.py") s!"import os\n\
      if os.environ.get(\"PYTHONHASHSEED\") is not None:\n\
      \x20   open({repr (dir / "looping").toString}, \"w\").close()\n\
      \x20   while True:\n\
      \x20       pass\n"
    let r ← IO.Process.output {
      cmd := python.toString
      args := #["-c", rmdirFailingDriver "kept" "kept.py-" limit, dir.toString]
      env := #[("PYTHONHASHSEED", none), ("TMPDIR", some tmp.toString),
        ("STRATA_TRACE_ROOT", some (dir / "root").toString)] }
    let want := "{'stem': 'kept', 'error': 'the generated program timed out under CPython'}\n"
    unless r.exitCode == 0 && r.stdout == want do
      throw <| .userError s!"TraceFolderTest: the runner's killed run that it can't clean up \
        gave (exit {r.exitCode}):\n{r.stdout}{r.stderr}"
    unless ← (dir / "looping").pathExists do return false
    -- The removal failed on the traced run's folder, which stays in the runner's temporary
    -- directory.
    let left ← tmp.readDir
    let inside ← left.mapM fun d => return (← d.path.readDir).map (·.fileName)
    unless left.map (·.fileName.startsWith "oracle-dyn-cwd.") == #[true] &&
        inside.map (·.map (·.startsWith "kept.py-")) == #[#[true]] do
      throw <| .userError s!"TraceFolderTest: the runner's failed removal left \
        {left.map (·.fileName)}, holding {inside}"
    return true
  -- The runner also reports the time-out when it can't remove the plain run's working directory.
  -- The plain run always loops, so any time limit kills it.
  IO.FS.withTempDir fun dir => do
    let tmp := dir / "tmp"
    IO.FS.createDirAll tmp
    IO.FS.writeFile (dir / "stuckPlain.py") "while True:\n    pass\n"
    let p ← IO.Process.output {
      cmd := python.toString
      args := #["-c", rmdirFailingDriver "stuckPlain" "oracle-dyn-cwd." 2, dir.toString]
      env := #[("PYTHONHASHSEED", none), ("TMPDIR", some tmp.toString)] }
    let want := "{'stem': 'stuckPlain', 'error': 'the generated program timed out under CPython'}\n"
    unless p.exitCode == 0 && p.stdout == want do
      throw <| .userError s!"TraceFolderTest: a plain run that the runner can't clean up gave \
        (exit {p.exitCode}):\n{p.stdout}{p.stderr}"
    -- The removal failed on the plain run's working directory, which stays.
    let left ← tmp.readDir
    unless left.map (·.fileName.startsWith "oracle-dyn-cwd.") == #[true] do
      throw <| .userError s!"TraceFolderTest: the runner's failed removal of the plain run's \
        working directory left {left.map (·.fileName)}"
  let nonUtf8 := if nonUtf8Ran then "the tracer traces a program in a checkout whose path isn't \
    valid UTF-8, " else ""
  IO.println s!"TraceFolderTest: two runs at once don't share a folder, the runner's two traced \
    runs of a program share one, the runner needs Python 3.10, {nonUtf8}a second run of the same \
    file in the same trace root stops, and the runner removes what a killed run left, or reports \
    the time-out when it can't"

#eval runTest

end StrataPython.TraceFolderTest
