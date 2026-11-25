/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Util.Sha256
public import StrataPython.Dyn.Verify.Runtime
public import Lean.Data.Json
public import Std.Data.HashMap
public import Std.Data.HashSet

set_option autoImplicit false

/-!
# PyHard's identity of its build

A report's `pyhard` names the build that wrote it. It identifies the build for the reader and checks
nothing: the tool that runs a proved script binds the build with its own fingerprint. It is the
sha256 of the canonical JSON list of these entries:
- `["program", h]`: the program file that runs. Under Brazil's envroot wrapper the process is the
  loader, whose command line names the program (`bin/pydyn.orig`) after `--library-path DIR`, and
  `["wrapper", h]` is then the wrapper, the command line's first element;
- `["python", h]` and `["executable", h]`: the `--python` file, and the real `sys.executable` that it
  runs, asked once with `executableQueryArgs`;
- for the `--python-path` entry number `i`, in order: `["path", i, p, h]` for every regular file
  under it at the relative path `p`, without `__pycache__` folders, a symlinked file by its
  target's content; and `["folder", i, p, q]` for a folder at `p` that the walk met before at `q`,
  which it doesn't walk again (each real folder once, by its device and inode); in the order of
  their relative paths, which also decides which of two names of one folder is walked.
Each `h` is a file's sha256. A file that can't be read fails the identity, and the run then has no
verdict, reason "internal". The identity can be computed only on Linux: it reads `/proc` and runs
GNU `find`. On other hosts it fails, so no run there is proved: a run that no earlier stage stopped
has no verdict, stage "build-identity".

`/usr/bin/find -L` lists each entry's files with their device, inode, size and times, in one child
process per entry. Each file's sha256 is cached in the file `sha256.cache` of a folder that only
PyHard's user may use (`cacheDir`), keyed by the file's device, inode, size, modification time and
status-change time, and written atomically; a digest is kept only for a file whose status-change
time, in whole seconds, is at least 2 below the hash's start time in whole seconds (so the change
came more than 1 second before the hash began), so that a rewrite within the times' resolution can't
keep its key. A request hashes only the files whose key changed. When the caller stops waiting
for a hash at the request's deadline, it adds the digests that the hash has computed so far to the
cache (`keepDigests`), so that a later run hashes only the files whose digests aren't in the cache
yet. A digest that the deadline cuts off isn't kept, since the built command exits at its report and
so ends the hash. So a file whose digest alone takes longer than the request's budget never enters
the cache. While the cache lacks the digest of PyHard's own program (on a new host, and after each new
build), no request whose budget is shorter than the time of that digest gets an identity.
-/

namespace StrataPython.Dyn.Verify.BuildHash

open Lean Strata.Dyn.Util

public section

@[expose] section

/-- What the identity reads: the program file that runs, the wrapper that started it if one did, the
`--python` file, and the `--python-path` entries. -/
structure Inputs where
  program : System.FilePath
  wrapper : Option System.FilePath := none
  python : System.FilePath
  pythonPath : List System.FilePath

/-- The elements of a `/proc/<pid>/cmdline` text: NUL-terminated strings. -/
def cmdlineArgs (b : ByteArray) : List String :=
  let parts := ((String.fromUTF8? b).getD "").splitOn "\x00"
  if parts.getLast? == some "" then parts.dropLast else parts

/-- The program and the wrapper of a process whose executable is `exe` and whose command line is
`args`: a loader (`ld-linux…`) runs the program that its command line names after
`--library-path DIR`, and the command line's first element names the wrapper; any other executable
is the program itself. -/
def programOf (exe : System.FilePath) (args : List String) :
    Except String (System.FilePath × Option System.FilePath) :=
  if (exe.fileName.getD "").startsWith "ld-linux" then
    match args with
    | wrapper :: "--library-path" :: _ :: program :: _ => .ok (program, some wrapper)
    | _ => .error "the loader's command line names no program after --library-path"
  else .ok (exe, none)

/-- The program file of this process and the wrapper that started it (`programOf`). -/
def runningProgram : IO (Except String (System.FilePath × Option System.FilePath)) := do
  try
    let exe ← IO.FS.realPath "/proc/self/exe"
    let args := cmdlineArgs (← IO.FS.readBinFile "/proc/self/cmdline")
    return programOf exe args
  catch e => return .error s!"the running program can't be found: {e}"

/-- The interpreter's arguments of the query of `sys.executable`: isolated mode (`-I`: no
environment variable, no user site folder, and no working folder on the import path), no site
module, no bytecode written, and the bytecode prefix `noBytecodePrefix`, so that no `.pyc` is read. -/
def executableQueryArgs : Array String :=
  #["-I", "-S", "-B", "-X", s!"pycache_prefix={noBytecodePrefix}", "-c",
    "import sys; sys.stdout.write(sys.executable)"]

/-- The real path of the executable that the interpreter `python` runs, as `sys.executable` says,
asked once with `executableQueryArgs`. -/
def pythonExecutable (python : String) : IO (Except String System.FilePath) := do
  try
    let out ← IO.Process.output { cmd := python, args := executableQueryArgs, env := #[("PYTHONPATH", none)] }
    unless out.exitCode == 0 && !out.stdout.isEmpty do
      return .error s!"{python} gives no sys.executable (exit {out.exitCode})"
    return .ok (← IO.FS.realPath out.stdout)
  catch e => return .error s!"{python} can't be asked for sys.executable: {e}"

/-! ## Listing files -/

/-- One entry that `find` lists: its type after symlinks (`f` a regular file, `d` a folder), the
key of its contents (device, inode, size, modification and status-change times), the whole seconds
of its status-change time, and its path relative to the walk's root. -/
structure Stat where
  type : String
  dev : String
  inode : String
  key : String
  ctime : Nat
  rel : String
  deriving Repr, Inhabited

/-- The `find` format of one entry: tab-separated fields, ended by a NUL. -/
def findFormat : String := "%Y\\t%D\\t%i\\t%s\\t%T@\\t%C@\\t%P\\0"

/-- The entries of `find`'s output `out` in the format `findFormat`. Only the last field, the path,
may hold a tab, so the fields after the sixth tab are that path. -/
def parseFind (out : String) : Except String (Array Stat) :=
  (out.splitOn "\x00").filter (!·.isEmpty) |>.toArray |>.mapM fun line =>
    match line.splitOn "\t" with
    | type :: dev :: inode :: size :: mtime :: ctime :: rest@(_ :: _) =>
      .ok { type, dev, inode, key := s!"{dev}:{inode}:{size}:{mtime}:{ctime}",
            ctime := ((ctime.splitOn ".").head?.bind String.toNat?).getD 0, rel := "\t".intercalate rest }
    | _ => .error s!"find gives an entry that can't be read: {line}"

/-- Whether `find`'s standard error `err` says only that it met file system loops, which it doesn't
walk. -/
def onlyLoops (err : String) : Bool :=
  (err.splitOn "\n").all fun l => l.isEmpty || (l.splitOn "File system loop detected").length > 1

/-- The entries of `path`, with symlinks followed: with `walk`, everything under it, without the
`__pycache__` folders and their contents; otherwise `path` itself. -/
def listEntries (path : System.FilePath) (walk : Bool) : IO (Except String (Array Stat)) := do
  let args := if walk then
      #["-L", path.toString, "-mindepth", "1", "(", "-name", "__pycache__", "-prune", ")", "-o", "-printf", findFormat]
    else #["-L", path.toString, "-maxdepth", "0", "-printf", findFormat]
  try
    let out ← IO.Process.output { cmd := "/usr/bin/find", args, env := #[("LC_ALL", some "C")] }
    unless out.exitCode == 0 || (out.exitCode == 1 && onlyLoops out.stderr) do
      return .error s!"the files under {path} can't be listed: {out.stderr.take 500}"
    return parseFind out.stdout
  catch e => return .error s!"the files under {path} can't be listed: {e}"

/-! ## The cache -/

/-- The name of the cache's file in its folder. -/
def cacheFile : String := "sha256.cache"

/-- The digests of a cache's text: one `key digest` per line; a line of another form is skipped. -/
def parseCache (text : String) : Std.HashMap String String :=
  (text.splitOn "\n").foldl (fun m l => match l.splitOn " " with
    | [k, h] => if h.length == 64 then m.insert k h else m
    | _ => m) {}

/-- The text of the digests `m`, sorted by key. -/
def cacheText (m : Std.HashMap String String) : String :=
  String.join ((m.toList.mergeSort (fun a b => a.1 ≤ b.1)).map fun (k, h) => s!"{k} {h}\n")

/-- This user's id, from `/proc/self/status`. -/
def userId : IO (Option String) := do
  try
    let t ← IO.FS.readFile "/proc/self/status"
    return ((t.splitOn "\n").find? (·.startsWith "Uid:")).bind fun l =>
      ((l.drop 4).trimAscii.toString.splitOn "\t").head?
  catch _ => return none

/-- The cache's folder, `pyhard-<uid>` in the system's temporary folder (`TMPDIR`, else `/tmp`),
made with mode 0700 when it is missing; none when it isn't a folder of this user with mode 0700, so
that another user's folder of that name is never read. -/
def cacheDir : IO (Option System.FilePath) := do
  let some uid ← userId | return none
  let tmp := ((← IO.getEnv "TMPDIR").filter (!·.isEmpty)).getD "/tmp"
  let dir : System.FilePath := tmp / s!"pyhard-{uid}"
  try
    unless ← dir.pathExists do
      IO.FS.createDirAll dir
      IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
    let out ← IO.Process.output { cmd := "/usr/bin/stat", args := #["-c", "%F:%u:%a", dir.toString] }
    if out.exitCode == 0 && out.stdout.trimAscii.toString == s!"directory:{uid}:700" then return some dir
    return none
  catch _ => return none

/-- The digests that the cache in `dir` holds. -/
def loadCache (dir : Option System.FilePath) : IO (Std.HashMap String String) := do
  let some d := dir | return {}
  try return parseCache (← IO.FS.readFile (d / cacheFile)) catch _ => return {}

/-- Write the digests `m` into the cache in `dir`, atomically: into a temporary file of this process
whose name ends with `suffix`, then renamed. A cache that can't be written is left as it is. -/
def saveCache (dir : Option System.FilePath) (m : Std.HashMap String String) (suffix : String := "") :
    IO Unit := do
  let some d := dir | return
  try
    let tmp := d / s!"{cacheFile}.{← IO.Process.getPID}{suffix}"
    IO.FS.writeFile tmp (cacheText m)
    IO.FS.rename tmp (d / cacheFile)
  catch _ => pure ()

/-- The current time in whole seconds since the epoch, from `date`; none when it can't be read. -/
def nowSeconds : IO (Option Nat) := do
  try
    let out ← IO.Process.output { cmd := "/usr/bin/date", args := #["+%s"] }
    return out.stdout.trimAscii.toString.toNat?
  catch _ => return none

/-- Add the digests `kept` to the cache in `dir`, which keeps its other digests: for a hash that the
caller stopped waiting for, so that a later run hashes only the files whose digests aren't in the
cache yet. It writes through a temporary file with the suffix ".kept", not the one that the hash's
own `saveCache` writes, so that the two writes never go into one file when the hash ends at the same
moment. -/
def keepDigests (dir : Option System.FilePath) (kept : List (String × String)) : IO Unit := do
  let old ← loadCache dir
  saveCache dir (kept.foldl (fun m (k, h) => m.insert k h) old) ".kept"

/-! ## The identity -/

/-- The digest of the file `path` with the entry `st`, from the cache `cache` when it holds the
file's key; otherwise read and hashed, and kept for the cache when its status-change time is at least
2 below `now` (both in whole seconds). A digest kept this way also goes onto the caller's list `kept`. `kept` is a
list, not a map: the caller's thread shares it with the hash's task, and Lean never updates a shared
value in place, so each insert into a shared map would copy the map, while a push onto a list only
adds a cell. `fresh` belongs to the hash alone, so its inserts don't copy. -/
def digest (cache : Std.HashMap String String) (fresh : IO.Ref (Std.HashMap String String))
    (kept : IO.Ref (List (String × String))) (now : Option Nat) (path : System.FilePath) (st : Stat) :
    IO (Except String String) := do
  if let some h := cache[st.key]? then
    fresh.modify (·.insert st.key h)
    return .ok h
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .error e => return .error s!"the file {path} can't be read: {e}"
  | .ok b =>
    let h := Sha256.hex b
    if now.any (st.ctime + 2 ≤ ·) then
      fresh.modify (·.insert st.key h)
      kept.modify ((st.key, h) :: ·)
    return .ok h

/-- The folders that hold the relative path `rel`: `a` and `a/b` for `a/b/c`. -/
def ancestors (rel : String) : List String :=
  let parts := rel.splitOn "/"
  (List.range (parts.length - 1)).map fun k => "/".intercalate (parts.take (k + 1))

/-- The entries of the `--python-path` entry number `i` at `root`, listed as `entries`, in the order
of their relative paths, so that the identity doesn't depend on the order in which the folder lists
them: a `["path", i, p, h]` for each regular file, by `hash`, and a `["folder", i, p, q]` for each
folder met before at `q`, whose contents are skipped. -/
def pathEntries (i : Nat) (root : System.FilePath) (entries : Array Stat)
    (hash : System.FilePath → Stat → IO (Except String String)) : IO (Except String (Array Json)) := do
  let mut seen : Std.HashMap (String × String) String := {}
  let mut skipped : Std.HashSet String := {}
  let mut out : Array Json := #[]
  for st in entries.qsort (fun a b => a.rel < b.rel) do
    if (ancestors st.rel).any skipped.contains then continue
    if st.type == "d" then
      match seen[(st.dev, st.inode)]? with
      | some first =>
        out := out.push (.arr #[.str "folder", toJson i, .str st.rel, .str first])
        skipped := skipped.insert st.rel
      | none => seen := seen.insert (st.dev, st.inode) st.rel
    else if st.type == "f" then
      match ← hash (root / st.rel) st with
      | .ok h => out := out.push (.arr #[.str "path", toJson i, .str st.rel, .str h])
      | .error e => return .error e
  return .ok out

/-- The identity's list for the inputs `b` (`Inputs`), with the interpreter's real executable
`exe`, each file's digest read from the cache `dir`'s digests or computed; and the digests to keep.
Each digest computed for the cache also goes onto the caller's list `kept` as the hash goes on. -/
def entriesOf (b : Inputs) (exe : System.FilePath) (dir : Option System.FilePath)
    (kept : IO.Ref (List (String × String))) :
    IO (Except String (Json × Std.HashMap String String)) := do
  let cache ← loadCache dir
  let fresh ← IO.mkRef ({} : Std.HashMap String String)
  let now ← nowSeconds
  let hash := digest cache fresh kept now
  let one (role : String) (p : System.FilePath) : IO (Except String Json) := do
    match ← listEntries p false with
    | .ok #[st] =>
      if st.type != "f" then return .error s!"{p} is not a regular file"
      return (← hash p st).map fun h => .arr #[.str role, .str h]
    | .ok _ => return .error s!"{p} can't be listed"
    | .error e => return .error e
  let mut out : Array Json := #[]
  let singles := [("program", some b.program), ("wrapper", b.wrapper), ("python", some b.python),
                  ("executable", some exe)]
  for (role, p?) in singles do
    let some p := p? | continue
    match ← one role p with
    | .ok j => out := out.push j
    | .error e => return .error e
  for (root, i) in b.pythonPath.zipIdx do
    let entries ← match ← listEntries root true with
      | .ok es => pure es
      | .error e => return .error e
    match ← pathEntries i root entries hash with
    | .ok es => out := out ++ es
    | .error e => return .error e
  return .ok (.arr out, ← fresh.get)

/-- PyHard's identity of its build (`Inputs`): the sha256 of the identity's list as canonical JSON
text. The interpreter's real executable is asked of `b.python`; the digests are read from and kept in
the cache in `dir`, if any, and each digest computed for the cache also goes onto the caller's list
`kept` as the hash goes on, so that a caller that stops waiting can keep them (`keepDigests`). -/
def identity (b : Inputs) (dir : Option System.FilePath) (kept : IO.Ref (List (String × String))) :
    IO (Except String String) := do
  let exe ← match ← pythonExecutable b.python.toString with
    | .ok e => pure e
    | .error e => return .error e
  match ← entriesOf b exe dir kept with
  | .error e => return .error e
  | .ok (j, fresh) =>
    saveCache dir fresh
    return .ok (Sha256.hex j.compress.toUTF8)

end

end -- public section

end StrataPython.Dyn.Verify.BuildHash
