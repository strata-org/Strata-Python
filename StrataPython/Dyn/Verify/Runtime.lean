/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Request
public import StrataPython.Admission.Lists
public import Std.Data.HashSet
public import Std.Data.HashMap

set_option autoImplicit false

/-!
# The runtime of a verify run, its command and the command's output

A runtime is a folder `DIR/<name>/` under the folder of the installed runtimes, with a
`manifest.json` of schema "pyhard-runtime/1". `Manifest.parse` reads the manifest's bytes, the same
bytes whose sha256 the report gives, and refuses a manifest that PyHard can't use:
- anything that the raw scan of `StrataDyn/Util/JsonScan.lean` in the StrataDyn package refuses, an object or an array
  nested more than `maxManifestDepth` deep, a number, or the escape of a lone surrogate;
- a field that isn't one of `manifestFields`, other than the fields that only the runtime's command
  reads (`commandOnlyFields`), or a missing one; another schema;
- a pinned file whose path isn't a safe relative path inside the folder, or whose sha256 isn't 64
  lowercase hex digits; `manifest.json` itself listed;
- a task model whose file isn't pinned, or a task model or generated module with a name that
  `moduleNameProblem` refuses: `pyhard`, `__main__`, a name that starts with `_pyhard_forms` (the
  modules of the clause forms) or, for a task model, with `_`, a module of CPython 3.12, a name of
  `reservedModules`, a dotted name or a name that isn't an identifier; two of them with one name;
- an admission rule set that PyHard doesn't know (`knownRuleSets`);
- claim rules that `parseClaimRules` refuses (`ClaimRules.lean`);
- no trusted entry `main-start` or no trusted entry `use-rules` (`requiredTrustedIds`); a `premises`
  object that doesn't map exactly the three roles "model-frames", "answer-values" and
  "runtime-files", each to a trusted entry of the manifest whose text is exactly the role's sentence
  (`roleSentences`);
- a command whose first element isn't `{python}`, or with another element that holds a `/` or
  names `{runtime}` or `{python}`, other than `{runtime}/<a pinned file>` (`argvProblem`).

`checkFolder` then refuses a runtime folder with a file that the manifest doesn't pin (other than
`manifest.json`), a pinned file that is missing or has another sha256, a folder that it holds twice
(through a symbolic link), an empty folder (no pin covers it, but the command can see it), a folder
that can't be read, or an entry that is neither a file nor a folder. It reads each pinned
file once, and keeps the bytes of the task models, which are the bytes that it hashed. The
runtime's command reads the folder's files itself, after the check, manifest.json included. So the run
rests on the premise "runtime-files" (`roleSentences`). It says that until the run ends, every path
in the folder keeps leading to the same file or folder and every such file keeps its bytes. It also
says that the command's result depends on the folder only through these paths and bytes, and that
a result of the command is the one that it would give if, for the whole run, it and the processes
that it starts could read every such file and list every such folder.

`runCommand` runs the runtime's command on the script's bytes in a fresh private folder (mode
0700) with the subfolders `in/`, `out/` and `work/`. The command runs with the bytecode prefix
`noBytecodePrefix`, and without its working folder on its import path (`childFlags`).
The command runs in a process group of its own, with the environment `childEnv` and none of the
caller's variables. At the run's deadline,
and when the command exits, every process of the group is stopped. Its standard error goes to a
file of the private folder, not to a pipe. A process that the command started in a session of its
own isn't in the group and may run on with that file open, but the run never waits for the file's
end: once the command has exited, it reads the file's first bytes and removes the file. When the
file holds more than 64 MiB (`maxStderrBytes`), the run stops the group. The shell that starts the
command also limits every file that the command and its processes write to 1 GiB (`maxFileBlocks`),
so a process in a session of its own can't grow the removed file without bound after the run.
`CommandResult.parse` reads its
`out/result.json`, of schema "pyhard-runtime-result/1", in exactly the form that the runtime's
command writes: its refusals, or the two trees, the generated modules, the call and read records
and the report entries. Anything else is malformed.
-/

namespace StrataPython.Dyn.Verify

open Lean Strata.Dyn.Verify Strata.Dyn.Util

public section

@[expose] section

/-! ## The manifest -/

/-- The schema of a runtime's manifest. -/
def manifestSchema : String := "pyhard-runtime/1"

/-- The fields of a manifest that PyHard reads. -/
def manifestFields : List String :=
  ["schema", "name", "argv", "files", "taskModels", "generatedModules", "reservedModules", "admission",
   "claims", "trusted", "reads", "premises"]

/-- The fields of a manifest that only the runtime's command reads. -/
def commandOnlyFields : List String := ["services", "botocoreRoot", "botocoreVersion", "denylist", "sources"]

/-- The deepest nesting of objects and arrays that a manifest may have. -/
def maxManifestDepth : Nat := 8

/-- The admission rule sets that PyHard runs. -/
def knownRuleSets : List String := ["aws-script"]

/-- The id of the trusted entry that says how the runtime starts a script. -/
def mainStartId : String := "main-start"

/-- The id of the trusted entry that says that the runtime's use rules and its call rewrite are
correct. -/
def useRulesId : String := "use-rules"

/-- The ids of the trusted entries that every manifest must have. -/
def requiredTrustedIds : List String := [mainStartId, useRulesId]

/-- The roles of the runtime's premises that the run rests on, each with its sentence. A manifest
maps each role to one of its trusted entries, whose text is exactly the sentence. -/
def roleSentences : List (String × String) := [
  ("model-frames", "A call of a model function rebinds no name that an admitted script's code can " ++
    "name, and changes no object that existed before the call and that the script's code can read. " ++
    "Such names are every name of the script's own module and of the builtins, and the members that " ++
    "it reads as M.n through a module it imports. Such objects are every object that the script made " ++
    "or that an earlier call returned, every element, key and value inside these at any depth, and " ++
    "every object that such a name holds."),
  ("answer-values", "Every value that a call of a model function returns, and every key, value and " ++
    "list element inside it at any depth, is None or has an exact built-in type: dict, list, str, " ++
    "int, float or bool."),
  ("runtime-files", "From the time PyHard reads the runtime's manifest.json until the verify run " ++
    "ends, the following stays true, whatever the runtime's command or any other process does. " ++
    "The runtime's path under the folder of the installed runtimes keeps leading to the same " ++
    "folder. Every path in that folder keeps leading to the same file or the same folder, and a " ++
    "path that leads to nothing keeps leading to nothing. Every file that such a path leads to " ++
    "keeps its bytes. A path in that folder only goes down from the folder, and it follows " ++
    "symbolic links, as PyHard's check of the runtime's folder does. In addition, the runtime's " ++
    "command meets two conditions. First, when the command gives a result, that result depends " ++
    "on the runtime's folder, and on the files and folders that the paths in that folder lead " ++
    "to, only through which of these paths lead to a file, which of them lead to a folder, and " ++
    "the bytes of these files. So nothing else about them, such as their permissions, their " ++
    "times, their extended attributes or the order of a folder's listing, can change a result " ++
    "that the command gives. Second, when the command gives a result, the command would give the " ++
    "same result if, for the whole run, it and every process that it starts, directly or through " ++
    "other processes, could read every one of these files and list every one of these folders.")]

/-- The prefix of the names of the modules of the clause forms. -/
def formsPrefix : String := "_pyhard_forms"

/-- A task model of a runtime: its module, and its pinned file. -/
structure TaskModel where
  module : String
  path : String
  deriving DecidableEq, Repr, Inhabited

/-- What a runtime's manifest says. -/
structure Manifest where
  name : String
  /-- The command, `{python}` first. -/
  argv : List String
  /-- Each pinned file's path in the runtime's folder, with its sha256, sorted by path. -/
  files : List (String × String)
  taskModels : List TaskModel
  /-- The names that the command may give the modules that it generates. -/
  generatedModules : List String
  /-- Module names that no model may have. -/
  reservedModules : List String
  /-- The admission rule sets to run. -/
  admission : List String
  rules : ClaimRules
  /-- Each role of `roleSentences`, with the id of the trusted entry that the manifest maps it to. -/
  premises : List (String × String)
  deriving Repr, Inhabited

/-- Why `p` isn't a safe relative path inside a folder, if it isn't: it is empty, starts with `/`,
holds a character other than an ASCII letter or digit, `.`, `_`, `/` and `-`, or has an empty part,
a part `.` or a part `..`. -/
def relPathProblem (p : String) : Option String :=
  if p.isEmpty then some "an empty path"
  else if p.startsWith "/" then some s!"the path '{p}' starts with '/'"
  else if p.toList.any (!isRuntimeNameChar ·) then some s!"the path '{p}' holds a character that a path may not hold"
  else
    let parts := p.splitOn "/"
    if parts.any (fun s => s.isEmpty || s == "." || s == "..") then
      some s!"the path '{p}' has an empty part, a part '.' or a part '..'"
    else none

/-- Whether `s` is a sha256 as hex: 64 lowercase hex digits. -/
def isSha256Hex (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- Why `name` can't be a model's module name, if it can't: `pyhard`, `__main__`, a name that
starts with `_pyhard_forms`, a name that starts with `_` unless `underscore` allows it, a module of
CPython 3.12, a name of `reserved`, or a name that isn't an identifier (a dotted name included). A
model with the name of a module that the interpreter has would replace it during verification
only. -/
def moduleNameProblem (reserved : List String) (underscore : Bool) (name : String) : Option String :=
  let what := s!"the module name '{name}'"
  if !StrataPython.Admission.isIdentifier name then some s!"{what} is not an identifier"
  else if name == "pyhard" || name == scriptModule then some s!"{what} is PyHard's own"
  else if name.startsWith formsPrefix then some s!"{what} starts with '{formsPrefix}'"
  else if !underscore && name.startsWith "_" then some s!"{what} starts with '_'"
  else if StrataPython.Admission.cpythonModulesSet.contains name then some s!"{what} is a module of CPython 3.12"
  else if reserved.contains name then some s!"{what} is reserved by the runtime"
  else none

/-- Why the command `argv` can't be run, if it can't: its first element isn't `{python}`, which
PyHard replaces by its interpreter, or another element holds a `/`, `{runtime}` or `{python}`,
other than `{runtime}/<f>` for a pinned file `f`, which PyHard replaces by that file's absolute
path. So no element names a file that the manifest doesn't pin, or depends on the working folder. -/
def argvProblem (files : List String) (argv : List String) : Option String :=
  match argv with
  | [] => some "the command is empty"
  | first :: rest =>
    if first != "{python}" then some s!"the command starts with '{first}', not with '\{python}'"
    else rest.findSome? fun a =>
      let pinned := a.startsWith "{runtime}/" && files.contains (a.drop "{runtime}/".length).toString
      if pinned then none
      else if a.contains '/' || (a.splitOn "{runtime}").length > 1 || (a.splitOn "{python}").length > 1 then
        some s!"the command's element '{a}' names a path other than a pinned file of the runtime"
      else none

/-- The strings of the array `j`, or why it isn't one. -/
def strings (what : String) (j : Json) : Except String (List String) := do
  let some xs := j.getArr?.toOption | throw s!"{what} is not an array"
  xs.toList.mapM fun x => match x.getStr? with
    | .ok s => pure s
    | .error _ => throw s!"{what} holds a value that is not a string"

/-- The members of the object `j`, each with its string value, sorted by key, or why it isn't one. -/
def stringMembers (what : String) (j : Json) : Except String (List (String × String)) := do
  let some kvs := j.getObj?.toOption | throw s!"{what} is not an object"
  kvs.toList.mapM fun (k, v) => match v.getStr? with
    | .ok s => pure (k, s)
    | .error _ => throw s!"the member '{k}' of {what} is not a string"

/-- The bytes `bytes` as a JSON value, read as `scanThenParse` reads them (no key twice in one
object, at most `depth` objects and arrays nested, no number with a fraction or an exponent or of
more than `maxDigits` characters), with no escape of a lone surrogate. -/
def scanParse (what : String) (bytes : ByteArray) (depth maxDigits : Nat) : Except String Json := do
  let (scan, j) ← scanThenParse what bytes depth maxDigits
  if let some pos := scan.loneSurrogate then throw s!"{what} holds the escape of a lone surrogate, at byte {pos}"
  return j

/-- The manifest that the bytes `bytes` hold, or why PyHard can't use it. -/
def Manifest.parse (bytes : ByteArray) : Except String Manifest := do
  let what := "the manifest"
  let j ← scanParse what bytes maxManifestDepth 0
  fieldsExactly what j manifestFields commandOnlyFields
  let schema ← field what j "schema" Json.getStr? "a string"
  unless schema == manifestSchema do throw s!"{what} has the schema '{schema}', not '{manifestSchema}'"
  let name ← field what j "name" Json.getStr? "a string"
  let argv ← strings "the manifest's argv" (← field what j "argv" pure "an array")
  let files ← stringMembers "the manifest's files" (← field what j "files" pure "an object")
  for (p, h) in files do
    if let some why := relPathProblem p then throw s!"the manifest pins {why}"
    if p == "manifest.json" then throw "the manifest pins manifest.json itself"
    unless isSha256Hex h do throw s!"the sha256 of the pinned file '{p}' is not 64 lowercase hex digits"
  let paths := files.map (·.1)
  let some tms := (← field what j "taskModels" pure "an array").getArr?.toOption
    | throw s!"the field 'taskModels' of {what} is not an array"
  let taskModels ← tms.toList.mapM fun t => do
    fieldsExactly "a task model" t ["module", "path"]
    let module ← field "a task model" t "module" Json.getStr? "a string"
    let path ← field s!"the task model '{module}'" t "path" Json.getStr? "a string"
    unless paths.contains path do throw s!"the file '{path}' of the task model '{module}' is not pinned"
    pure { module, path : TaskModel }
  let generatedModules ← strings "the manifest's generatedModules" (← field what j "generatedModules" pure "an array")
  let reservedModules ← strings "the manifest's reservedModules" (← field what j "reservedModules" pure "an array")
  let admission ← strings "the manifest's admission" (← field what j "admission" pure "an array")
  if let some s := admission.find? (!knownRuleSets.contains ·) then
    throw s!"{what} names the admission rule set '{s}', which PyHard doesn't know"
  let rules ← parseClaimRules j
  -- The models' names.
  for t in taskModels do
    if let some why := moduleNameProblem reservedModules false t.module then
      throw s!"the task model: {why}"
  for g in generatedModules do
    if let some why := moduleNameProblem reservedModules true g then
      throw s!"the generated module: {why}"
  if let some n := firstRepeated (taskModels.map (·.module) ++ generatedModules) then
    throw s!"{what} names the module '{n}' twice among its task models and generated modules"
  -- The trusted entries that every run rests on.
  for id in requiredTrustedIds do
    unless rules.trusted.any (·.id == id) do
      throw s!"{what} has no trusted entry '{id}'"
  let premises ← stringMembers "the manifest's premises" (← field what j "premises" pure "an object")
  if let some (k, _) := premises.find? (fun (k, _) => !roleSentences.any (·.1 == k)) then
    throw s!"the manifest's premises map '{k}', which is no role"
  for (role, sentence) in roleSentences do
    let some (_, id) := premises.find? (·.1 == role) | throw s!"the manifest's premises map no entry to '{role}'"
    match rules.trusted.find? (·.id == id) with
    | some (.text _ text) =>
      unless text == sentence do
        throw s!"the trusted entry '{id}' that the premises map to '{role}' doesn't have the role's sentence"
    | _ => throw s!"the premises map '{role}' to '{id}', which is not a trusted entry of the manifest"
  if let some why := argvProblem paths argv then throw why
  return { name, argv, files, taskModels, generatedModules, reservedModules, admission, rules, premises }

/-- The clause forms of the manifest's `requires` properties, in the properties' order, each with
its property and the name of its module: `_pyhard_forms_<k>` for the k-th. -/
def Manifest.forms (m : Manifest) : List (Property × String × String) :=
  let rs := m.rules.properties.filterMap fun p => match p.shape with
    | .requires _ forms => some (p, forms)
    | _ => none
  rs.zipIdx.map fun ((p, forms), k) => (p, s!"{formsPrefix}_{k}", forms)

/-! ## The runtime's folder -/

/-- The most entries that `listFolder` reads. -/
def maxFolderEntries : Nat := 1000000

/-- The regular files under the folder `dir`, as paths relative to it, following symbolic links;
or why the folder can't be used: an entry that is neither a file nor a folder (a broken link
included), a folder that it would enter twice, an empty folder, a folder that it can't read, or more
than `maxFolderEntries` entries. -/
def listFolder (dir : System.FilePath) : IO (Except String (Array String)) := do
  let mut todo : Array (String × System.FilePath) := #[("", dir)]
  let mut entered : Std.HashSet String := {}
  let mut files : Array String := #[]
  let mut seen := 0
  for _ in [0:maxFolderEntries] do
    let some (rel, path) := todo.back? | return .ok files
    todo := todo.pop
    let what := if rel.isEmpty then "the runtime's folder" else s!"the runtime's folder '{rel}'"
    let real ← match ← (IO.FS.realPath path).toBaseIO with
      | .ok p => pure p
      | .error e => return .error s!"{what} can't be read: {e}"
    if entered.contains real.toString then
      return .error s!"the runtime's folder holds the folder '{real}' twice"
    entered := entered.insert real.toString
    let entries ← match ← path.readDir.toBaseIO with
      | .ok es => pure es
      | .error e => return .error s!"{what} can't be read: {e}"
    if entries.isEmpty then
      return .error (if rel.isEmpty then "the runtime's folder is empty"
        else s!"the runtime's folder holds the empty folder '{rel}'")
    for e in entries do
      seen := seen + 1
      if seen > maxFolderEntries then return .error "the runtime's folder holds too many entries"
      let erel := if rel.isEmpty then e.fileName else s!"{rel}/{e.fileName}"
      match ← (e.path.metadata).toBaseIO with
      | .ok { type := .dir, .. } => todo := todo.push (erel, e.path)
      | .ok { type := .file, .. } => files := files.push erel
      | _ => return .error s!"the runtime's folder holds '{erel}', which is neither a file nor a folder"
  return .error "the runtime's folder holds too many entries"

/-- A runtime whose folder `checkFolder` checked. -/
structure Runtime where
  /-- The runtime's folder, as an absolute path. -/
  dir : System.FilePath
  manifest : Manifest
  /-- The sha256 of the bytes of manifest.json that were read. -/
  sha256 : String
  /-- Each task model with the bytes of its file that were hashed. -/
  taskModelBytes : List (TaskModel × ByteArray)

/-- The runtime `m` in the folder `dir`, whose manifest.json's bytes have the sha256 `sha`, after
the checks of its folder: every pinned file has its sha256, and the folder holds no other file
than these and manifest.json. -/
def checkFolder (dir : System.FilePath) (m : Manifest) (sha : String) : IO (Except String Runtime) := do
  let listed ← match ← listFolder dir with
    | .ok fs => pure fs
    | .error e => return .error e
  let pinned : Std.HashSet String := Std.HashSet.ofList (m.files.map (·.1))
  if let some f := listed.find? (fun f => f != "manifest.json" && !pinned.contains f) then
    return .error s!"the runtime's folder holds the file '{f}', which the manifest doesn't pin"
  let present : Std.HashSet String := Std.HashSet.ofArray listed
  let mut models : List (TaskModel × ByteArray) := []
  for (p, h) in m.files do
    unless present.contains p do return .error s!"the pinned file '{p}' is missing"
    let bytes ← match ← (IO.FS.readBinFile (dir / p)).toBaseIO with
      | .ok b => pure b
      | .error e => return .error s!"the pinned file '{p}' can't be read: {e}"
    unless Sha256.hex bytes == h do return .error s!"the pinned file '{p}' doesn't have its sha256"
    for t in m.taskModels do
      if t.path == p then models := models ++ [(t, bytes)]
  return .ok { dir, manifest := m, sha256 := sha, taskModelBytes := models }

/-- What finding the runtime gives. -/
inductive Found where
  /-- No runtime of that name is installed: refused, rule "unknown-runtime". -/
  | unknown (message : String)
  /-- The runtime can't be used: "runtime-invalid". -/
  | invalid (sha256 : Option String) (message : String)
  | ok (r : Runtime)

/-- The runtime named `name` under the folder `runtimes`, whose name `runtimeNameProblem` accepts:
its manifest.json read once, hashed and parsed, and its folder checked. -/
def findRuntime (runtimes : System.FilePath) (name : String) : IO Found := do
  let dir := runtimes / name
  let file := dir / "manifest.json"
  unless ← file.pathExists do return .unknown s!"no runtime named '{name}' is installed"
  let bytes ← match ← (IO.FS.readBinFile file).toBaseIO with
    | .ok b => pure b
    | .error e => return .invalid none s!"the runtime's manifest.json can't be read: {e}"
  let sha := Sha256.hex bytes
  let m ← match Manifest.parse bytes with
    | .ok m => pure m
    | .error e => return .invalid (some sha) e
  unless m.name == name do
    return .invalid (some sha) s!"the manifest names the runtime '{m.name}', not '{name}'"
  let real ← match ← (IO.FS.realPath dir).toBaseIO with
    | .ok p => pure p
    | .error e => return .invalid (some sha) s!"the runtime's folder can't be read: {e}"
  match ← checkFolder real m sha with
  | .ok r => return .ok r
  | .error e => return .invalid (some sha) e

/-! ## The runtime's command -/

/-- The folders of one run of the runtime's command, inside the run's private folder. -/
structure CommandFolders where
  /-- `in/source.bytes`: the script's bytes, under a name that nothing can import. -/
  source : System.FilePath
  /-- `out/`, where the command writes result.json and its files. -/
  out : System.FilePath
  /-- `work/`, empty: the command's working folder, which `-P` keeps off its import path. -/
  work : System.FilePath
  /-- `stderr`, the file of the command's standard error, which the shell of `stderrToFile` makes. -/
  stderr : System.FilePath

/-- The folders of a command's run in the private folder `root`, created, with the script's bytes
written. -/
def CommandFolders.create (root : System.FilePath) (bytes : ByteArray) : IO CommandFolders := do
  for d in ["in", "out", "work"] do
    IO.FS.createDirAll (root / d)
  let f : CommandFolders := { source := root / "in" / "source.bytes", out := root / "out",
                              work := root / "work", stderr := root / "stderr" }
  IO.FS.writeBinFile f.source bytes
  return f

/-- The bytecode prefix of every Python child of PyHard (`-X pycache_prefix` and
`PYTHONPYCACHEPREFIX`). `/dev/null` is no folder, so every lookup of a `.pyc` under the prefix
fails, and no process can create a file there; and with a prefix, CPython reads no `.pyc` beside a
source either. -/
def noBytecodePrefix : String := "/dev/null/no-bytecode"

/-- The interpreter's options of every Python child of PyHard: `-P`, so that the import path doesn't
start with the working folder, and the bytecode prefix `noBytecodePrefix`. -/
def childFlags : Array String := #["-P", "-X", s!"pycache_prefix={noBytecodePrefix}"]

/-- The arguments of the runtime's command after the interpreter: `childFlags`, the manifest's
elements after `{python}`, each `{runtime}/` replaced by the runtime's folder, then the command's own
options. -/
def commandArgs (r : Runtime) (f : CommandFolders) : Array String :=
  let dir := r.dir.toString
  childFlags ++
    (r.manifest.argv.drop 1).toArray.map (fun a =>
      if a.startsWith "{runtime}/" then dir ++ (a.drop "{runtime}".length).toString else a) ++
    #["--runtime-dir", dir, "--source", f.source.toString, "--out", f.out.toString,
      "--pin-sha256", r.sha256]

/-- The variables that PyHard sets for a Python child, which also reach the Python processes that it
starts: the import path `pythonPath`, no bytecode written, the bytecode prefix `noBytecodePrefix`,
no working folder on the import path (when no entry of `pythonPath` leads to the child's working
folder, `checkedConfig`), and no user site folder, whose `.pth` files a run without `-S` would run. -/
def pythonSets (pythonPath : List String) : Array (String × String) :=
  #[("PYTHONPATH", ":".intercalate pythonPath), ("PYTHONDONTWRITEBYTECODE", "1"),
    ("PYTHONPYCACHEPREFIX", noBytecodePrefix), ("PYTHONSAFEPATH", "1"), ("PYTHONNOUSERSITE", "1")]

/-- The environment that PyHard gives each of its Python children, the same whatever the caller's
environment is (the shell that starts a child adds `PWD` and `SHLVL`, and CPython adds `LC_CTYPE`):
`PATH` with the system's folders, a `HOME` below `/dev/null`, so that every lookup in the home
folder (e.g. of `~/.aws`) fails, and the variables of `pythonSets pythonPath`. A child gets none of
the caller's variables, so none of the caller's loader variables (e.g. `LD_PRELOAD`,
`LD_LIBRARY_PATH`), shell variables or locale reaches it. -/
def childEnv (pythonPath : List String) : Array (String × Option String) :=
  #[("PATH", some "/usr/bin:/bin"), ("HOME", some "/dev/null/no-home")] ++
    (pythonSets pythonPath).map fun (n, v) => (n, some v)

/-- Whether the real path `p` is `/proc` or `/dev` or under them, whose files the kernel makes and
may make differently for each process. -/
def kernelPath (p : String) : Bool :=
  p == "/proc" || p.startsWith "/proc/" || p == "/dev" || p.startsWith "/dev/"

/-- Whether the resolution of the absolute path `p` passes through `/proc` or `/dev` (`kernelPath`):
it follows each component, and each symbolic link by its target (read with `/usr/bin/readlink`),
and checks every path on the way. A path through them may lead to another file in another process,
e.g. through `/proc/self/cwd`. Any other path leads the processes that share this process's root and
mounts, such as its children, to the same file, unless a file system answers each process
differently (e.g. a FUSE file system that its user mounts); the run assumes that no path of the
run does. An error when a path on the way or a link's target can't be read, or when
there are more than 40 links. -/
def throughKernel (p : String) : IO (Except String Bool) := do
  let mut todo : List String := (p.splitOn "/").filter (· != "")
  let mut cur : String := ""
  let mut links := 0
  for _ in [0:4096] do
    match todo with
    | [] => return .ok false
    | c :: rest =>
      todo := rest
      if c == "." then continue
      if c == ".." then
        cur := "/".intercalate (cur.splitOn "/").dropLast
        continue
      let next := cur ++ "/" ++ c
      if kernelPath next then return .ok true
      match ← (System.FilePath.mk next).symlinkMetadata.toBaseIO with
      | .error e => return .error s!"'{next}' can't be read: {e}"
      | .ok md =>
        unless md.type == .symlink do
          cur := next
          continue
        links := links + 1
        if links > 40 then return .error s!"'{p}' has more than 40 links"
        let out ← match ← (IO.Process.output { cmd := "/usr/bin/readlink", args := #[next], inheritEnv := false,
                                               env := #[("PATH", some "/usr/bin:/bin")] }).toBaseIO with
          | .ok o => pure o
          | .error e => return .error s!"'{next}' can't be read: {e}"
        unless out.exitCode == 0 && out.stdout.endsWith "\n" do
          return .error s!"'{next}' can't be read: readlink exited with {out.exitCode}"
        let target := (out.stdout.dropEnd 1).toString
        if target.startsWith "/" then cur := ""
        todo := (target.splitOn "/").filter (· != "") ++ todo
  return .error s!"'{p}' has too many steps"

/-- The first entry of the import path `pythonPath` that isn't an absolute path without `:`, if any.
CPython reads an empty or relative entry against the working folder, so such an entry would put the
working folder back on the import path, and a `:` would split an entry in two. -/
def importPathError? (pythonPath : List String) : Option String :=
  pythonPath.find? fun e => !(System.FilePath.mk e).isAbsolute || e.contains ':'

/-- How a run of the runtime's command ended. -/
inductive CommandExit where
  /-- It exited with `code`; `stderr` is the start of what the run read of its standard error. -/
  | exited (code : UInt32) (stderr : String)
  /-- It couldn't be started. -/
  | notStarted (message : String)
  /-- The run's deadline came first, and the command was stopped. -/
  | deadline
  /-- Its standard error grew past `maxStderrBytes`, and the command was stopped. -/
  | stderrLimit

/-- How many bytes of the command's standard error a message quotes. -/
def stderrExcerpt : Nat := 2000

/-- The most bytes that the file of the command's standard error may hold (64 MiB): past that size,
the run stops the command. -/
def maxStderrBytes : Nat := 64 * 1024 * 1024

/-- The size limit of every file that the runtime's command and its processes write, in blocks of
512 bytes (`ulimit -f`; 1 GiB). It bounds the file of the command's standard error also after the
run, while a process that the command started in a session of its own may still write to it. -/
def maxFileBlocks : Nat := 2097152

/-- The first `n` bytes of the file `p`, or all of its bytes when it has fewer. -/
def readPrefix (p : System.FilePath) (n : Nat) : IO ByteArray := do
  let h ← IO.FS.Handle.mk p .read
  let mut out := ByteArray.empty
  while out.size < n do
    let chunk ← h.read (n - out.size).toUSize
    if chunk.isEmpty then break
    out := out ++ chunk
  return out

/-- The shell script that runs the runtime's command with its standard error in a file: it limits
every file that it and its processes write to `maxFileBlocks` blocks, makes the file that its first
argument names its own standard error, then replaces itself with its other arguments, the command.
The command so keeps the shell's process, with its group, and gets the arguments that it would get
without the script. -/
def stderrToFile : String := s!"ulimit -f {maxFileBlocks}; exec 2>\"$1\"; shift; exec \"$@\""

/-- The bytes `b` as text: their longest prefix that is UTF-8, among those that drop at most the 3
bytes of a character that the end cuts; "" if none is. -/
def utf8Prefix (b : ByteArray) : String :=
  ((List.range 4).findSome? fun k => String.fromUTF8? (b.extract 0 (b.size - k))).getD ""

/-- Stop every process of the group of `child`, a child started with `setsid`, and wait for `child`
to end. With `setsid`, `kill` stops the whole process group (SIGKILL). Right after the spawn, the
child may not have made its group yet, and a kill then finds no group and stops nothing; so the
kill is sent again every 10 ms until the child has ended, for at most 60 s by the monotonic clock.
Once the child has ended, one more kill stops the processes that it started after a kill that missed
its group: the group stays while one of them lives. -/
def stopGroup {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) : IO Unit := do
  let giveUp := (← IO.monoMsNow) + 60000
  repeat
    try child.kill catch _ => pure ()
    if (← child.tryWait).isSome then
      try child.kill catch _ => pure ()
      return
    if (← IO.monoMsNow) ≥ giveUp then break
    IO.sleep 10
  try discard child.wait catch _ => pure ()

/-- Run the runtime `r`'s command with the interpreter `python`, its import path `pythonPath`, in
the folders `f`, in a process group of its own, until the monotonic clock reaches `deadline` (in
milliseconds); then stop every process of the group. When the command exits first, every process
that it started and that is still in its group is stopped too. Stopping sends SIGKILL to the group
(`stopGroup`), which no process can catch or ignore. The command's
standard error goes to the file `f.stderr` (`stderrToFile`), whose first `stderrExcerpt` bytes are
read once the command has exited; then the file is removed. When the file holds more than
`maxStderrBytes` bytes, while the command runs or once it has exited, the run stops the group and
ends with `stderrLimit`. -/
def runCommand (r : Runtime) (python : String) (pythonPath : List String) (f : CommandFolders)
    (deadline : Nat) : IO CommandExit := do
  let child ← match ← (IO.Process.spawn
      { cmd := "/bin/sh", args := #["-c", stderrToFile, "sh", f.stderr.toString, python] ++ commandArgs r f,
        cwd := some f.work, env := childEnv pythonPath, inheritEnv := false, stdin := .null, stdout := .null,
        stderr := .null, setsid := true }).toBaseIO with
    | .ok c => pure c
    | .error e => return .notStarted (toString e)
  let stop : IO Unit := stopGroup child
  -- The size of the file of the command's standard error; 0 while the shell hasn't made it.
  let stderrSize : IO Nat := do
    match ← f.stderr.metadata.toBaseIO with
    | .ok m => pure m.byteSize.toNat
    | .error _ => pure 0
  let wait : IO CommandExit := do
    try
      repeat
        if let some code ← child.tryWait then
          -- The processes that the command started and left running in its group stop with it.
          -- One that it started in a session of its own isn't stopped, and may still write to the
          -- file; the excerpt is what the file holds now.
          try child.kill catch _ => pure ()
          if (← stderrSize) > maxStderrBytes then return .stderrLimit
          let err ← match ← (readPrefix f.stderr stderrExcerpt).toBaseIO with
            | .ok b => pure (utf8Prefix b)
            | .error _ => pure "(its standard error can't be read)"
          return .exited code err
        if (← stderrSize) > maxStderrBytes then
          stop
          return .stderrLimit
        if (← IO.monoMsNow) ≥ deadline then
          stop
          return .deadline
        IO.sleep 10
      pure .deadline
    catch e =>
      stop
      pure (.notStarted (toString e))
  let exit ← wait
  try IO.FS.removeFile f.stderr catch _ => pure ()
  return exit

/-! ## The command's output -/

/-- The schema of the command's result.json. -/
def resultSchema : String := "pyhard-runtime-result/1"

/-- The stages of the runtime's command, which its refusals name. -/
def commandStages : List String := ["use-rules", "rewrite", "models"]

/-- The deepest nesting of objects and arrays that a result.json may have. -/
def maxResultDepth : Nat := 8

/-- The most characters that a number of result.json may have. -/
def maxResultDigits : Nat := 20

/-- What a record of result.json's `calls` is: a rewritten call of an operation, or a rewritten read
of an answer's member. -/
inductive RecordKind where
  | call
  | read
  deriving DecidableEq, Repr, Inhabited

/-- The kind as result.json names it. -/
def RecordKind.text : RecordKind → String
  | .call => "call"
  | .read => "read"

/-- A record of a rewritten call or read: the byte range of the call node in both trees, the
function that it calls, and the operation's display name. -/
structure CallRecord where
  start : Nat
  stop : Nat
  function : String
  operation : String
  kind : RecordKind
  deriving DecidableEq, Repr, Inhabited

/-- What a report entry says about a function of a generated module, for a report's hints. -/
inductive OperationEntry where
  /-- A call of an operation that may change the account, by an action of an access level. -/
  | write (action level raises : String)
  /-- A call of an operation that is denied for a reason. -/
  | denied (reason raises : String)
  /-- A call of an operation that changes nothing. -/
  | readOnly (raises : String)
  /-- A read of an answer's member, which is complete with one page: the answer's next-page token,
  and the call's limit key with its largest value. -/
  | onePage (outputToken limitKey : String) (limitMax : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The kind of record that an entry describes. -/
def OperationEntry.kind : OperationEntry → RecordKind
  | .onePage .. => .read
  | _ => .call

/-- The report entries of the generated modules. -/
structure Entries where
  module : String
  defaultProperty : String
  displayNames : List (String × String)
  operations : List (String × OperationEntry)
  deriving DecidableEq, Repr, Inhabited

/-- What the runtime's command gives when it refuses nothing. -/
structure CommandOutput where
  /-- The file names in the out folder of the verified tree and of the admitted tree. -/
  tree : String
  admissionTree : String
  /-- Each generated module, with its file name in the out folder. -/
  modules : List (String × String)
  /-- The records of the rewritten calls and reads, sorted by start. -/
  records : Array CallRecord
  entries : Entries
  deriving Repr, Inhabited

/-- What result.json says. -/
inductive CommandResult where
  | refused (refusals : Array Refusal)
  | output (o : CommandOutput)
  deriving Repr, Inhabited

/-- Why `f` isn't a file name of the out folder, if it isn't. -/
def plainFileProblem (f : String) : Option String :=
  if f.isEmpty || f == "." || f == ".." || f.contains '/' || f == "result.json" then
    some s!"'{f}' is not a file name of the out folder"
  else none

/-- The string field `k` of `j`. -/
def strField (what : String) (j : Json) (k : String) : Except String String :=
  field what j k Json.getStr? "a string"

/-- The natural-number field `k` of `j`. -/
def natField (what : String) (j : Json) (k : String) : Except String Nat :=
  field what j k Json.getNat? "a natural number"

/-- The refusal of the command that `j` holds, with its range turned into the script's bytes `src`. -/
def parseCommandRefusal (src : Source) (j : Json) : Except String Refusal := do
  let what := "a refusal of result.json"
  fieldsExactly what j ["stage", "rule", "line", "col", "endLine", "endCol", "message"]
  let stage ← strField what j "stage"
  unless commandStages.contains stage do throw s!"{what} has the stage '{stage}'"
  let rule ← strField what j "rule"
  let message ← strField what j "message"
  let (l, c, el, ec) := (← natField what j "line", ← natField what j "col", ← natField what j "endLine",
    ← natField what j "endCol")
  let some start := src.offsetOf l c | throw s!"{what} starts at {l}:{c}, which is not in the source"
  let some stop := src.offsetOf el ec | throw s!"{what} ends at {el}:{ec}, which is not in the source"
  unless start ≤ stop do throw s!"{what} ends before it starts"
  return { stage, rule := some rule, message, site := some (scriptSite start stop) }

/-- The record that `j` holds. -/
def parseRecord (j : Json) : Except String CallRecord := do
  let what := "a record of result.json's calls"
  let kind ← strField what j "kind"
  let kind ← match kind with
    | "call" => fieldsExactly what j ["start", "stop", "function", "operation", "kind"]; pure RecordKind.call
    | "read" =>
      fieldsExactly what j ["start", "stop", "function", "operation", "kind", "changes"]
      unless (← strField what j "changes") == "none" do throw s!"{what} has another 'changes' than \"none\""
      pure RecordKind.read
    | k => throw s!"{what} has the kind '{k}'"
  return { start := ← natField what j "start", stop := ← natField what j "stop",
           function := ← strField what j "function", operation := ← strField what j "operation", kind }

/-- The operation entry that `j` holds: exactly one of its four forms. -/
def parseOperationEntry (name : String) (j : Json) : Except String OperationEntry := do
  let what := s!"the entry of '{name}' in result.json"
  match ← strField what j "kind" with
  | "call" =>
    match ← strField what j "access" with
    | "write" =>
      match j.getObjVal? "reason" with
      | .ok _ =>
        fieldsExactly what j ["kind", "access", "reason", "raises"]
        return .denied (← strField what j "reason") (← strField what j "raises")
      | .error _ =>
        fieldsExactly what j ["kind", "access", "action", "level", "raises"]
        return .write (← strField what j "action") (← strField what j "level") (← strField what j "raises")
    | "read-only" =>
      fieldsExactly what j ["kind", "access", "raises"]
      return .readOnly (← strField what j "raises")
    | a => throw s!"{what} has the access '{a}'"
  | "read" =>
    fieldsExactly what j ["kind", "fact", "outputToken", "limitKey", "limitMax"]
    unless (← strField what j "fact") == "one-page" do throw s!"{what} has another fact than \"one-page\""
    return .onePage (← strField what j "outputToken") (← strField what j "limitKey") (← natField what j "limitMax")
  | k => throw s!"{what} has the kind '{k}'"

/-- The members of the object `j`, each parsed by `p`, sorted by key. -/
def membersWith {β : Type} (what : String) (j : Json) (p : String → Json → Except String β) :
    Except String (List (String × β)) := do
  let some kvs := j.getObj?.toOption | throw s!"{what} is not an object"
  kvs.toList.mapM fun (k, v) => do pure (k, ← p k v)

/-- What the result.json bytes `bytes` say, for the runtime `rt` run on the script `src` for the
request's runtime `name`, or why they are malformed. -/
def CommandResult.parse (rt : Runtime) (name : String) (src : Source) (bytes : ByteArray) :
    Except String CommandResult := do
  let what := "result.json"
  let j ← scanParse what bytes maxResultDepth maxResultDigits
  let schema ← strField what j "schema"
  unless schema == resultSchema do throw s!"{what} has the schema '{schema}'"
  let runtime ← strField what j "runtime"
  unless runtime == name do throw s!"{what} names the runtime '{runtime}', not '{name}'"
  let pin ← strField what j "pinSha256"
  unless pin == rt.sha256 do throw s!"{what} has another pin than the manifest's sha256"
  let some refusals := (← field what j "refusals" pure "an array").getArr?.toOption
    | throw s!"the field 'refusals' of {what} is not an array"
  if !refusals.isEmpty then
    fieldsExactly what j ["schema", "runtime", "pinSha256", "refusals"]
    return .refused (← refusals.mapM (parseCommandRefusal src))
  fieldsExactly what j ["schema", "runtime", "pinSha256", "refusals", "tree", "admissionTree", "modules",
    "calls", "entries"]
  let tree ← strField what j "tree"
  let admissionTree ← strField what j "admissionTree"
  for f in [tree, admissionTree] do
    if let some why := plainFileProblem f then throw s!"{what}: {why}"
  let some ms := (← field what j "modules" pure "an array").getArr?.toOption
    | throw s!"the field 'modules' of {what} is not an array"
  let modules ← ms.toList.mapM fun mj => do
    fieldsExactly "a module of result.json" mj ["name", "file"]
    let n ← strField "a module of result.json" mj "name"
    let f ← strField s!"the module '{n}' of result.json" mj "file"
    if let some why := plainFileProblem f then throw s!"{what}: {why}"
    unless rt.manifest.generatedModules.contains n do
      throw s!"{what} generates the module '{n}', which the manifest doesn't list"
    pure (n, f)
  if let some n := firstRepeated (modules.map (·.1)) then throw s!"{what} generates the module '{n}' twice"
  if let some f := firstRepeated ([tree, admissionTree].eraseDups ++ modules.map (·.2)) then
    throw s!"{what} names the file '{f}' twice"
  let some cs := (← field what j "calls" pure "an array").getArr?.toOption
    | throw s!"the field 'calls' of {what} is not an array"
  let records ← cs.mapM parseRecord
  let ej ← field what j "entries" pure "an object"
  fieldsExactly "the entries of result.json" ej ["module", "defaultProperty", "displayNames", "operations"]
  let entries : Entries := {
    module := ← strField "the entries of result.json" ej "module"
    defaultProperty := ← strField "the entries of result.json" ej "defaultProperty"
    displayNames := ← stringMembers "the display names of result.json"
      (← field "the entries of result.json" ej "displayNames" pure "an object")
    operations := ← membersWith "the operations of result.json"
      (← field "the entries of result.json" ej "operations" pure "an object") parseOperationEntry }
  if modules.isEmpty then
    unless entries.displayNames.isEmpty && entries.operations.isEmpty && records.isEmpty do
      throw s!"{what} generates no module, but has display names, operations or records"
  else unless modules.any (·.1 == entries.module) do
    throw s!"the entries of {what} are for the module '{entries.module}', which it doesn't generate"
  -- The records: sorted by start, each range once and inside the source, each kind's entry, and
  -- each read function a read function of the manifest.
  let operations : Std.HashMap String OperationEntry := Std.HashMap.ofList entries.operations
  let readFunctions : Std.HashSet String := Std.HashSet.ofList (rt.manifest.rules.reads.map (·.function))
  let mut ranges : Std.HashSet (Nat × Nat) := {}
  let mut last := 0
  for r in records do
    unless r.start < r.stop && r.stop ≤ src.bytes.size do
      throw s!"the record of '{r.function}' at bytes {r.start} to {r.stop} doesn't fit the source"
    unless last ≤ r.start do throw s!"the records of {what} are not sorted by start"
    last := r.start
    if ranges.contains (r.start, r.stop) then
      throw s!"two records of {what} have the range of bytes {r.start} to {r.stop}"
    ranges := ranges.insert (r.start, r.stop)
    match operations[r.function]? with
    | some e =>
      unless e.kind == r.kind do
        throw s!"the record of '{r.function}' is a {r.kind.text}, and its entry is not"
    | none => throw s!"the record of '{r.function}' has no entry"
    if r.kind == .read && !readFunctions.contains r.function then
      throw s!"the read record of '{r.function}' names no read function of the manifest"
  return .output { tree, admissionTree, modules, records, entries }

end

end -- public section

end StrataPython.Dyn.Verify
