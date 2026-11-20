/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

import StrataPython.Admission.Builtins
import StrataPython.Dyn.Sem.Assembly
import StrataPython.Dyn.Sem.Table
import StrataDyn.DDMRead
import StrataDyn.Exec.Run
meta import StrataPython.Admission.Builtins
meta import StrataPython.Dyn.Sem.Assembly
meta import StrataPython.Dyn.Sem.Table
meta import StrataDyn.DDMRead
meta import StrataDyn.Exec.Run

set_option autoImplicit false

/-! # Every builtin that the admission pass admits has a body in the semantics

Each entry of the admission pass's list of builtins (`StrataPython/Admission/Builtins.lean`) is
checked against the key under which the Python semantics finds its body:

* a function: its body in `Assembly.impls.function`;
* a callable class: a class call runs the `tp_new` of the first class along the class's MRO that
  has `__new__`, then the `__init__` of the first class that has `__init__` (`Proto.typeCallN`),
  so both have a body in `Assembly.impls.method`;
* a class admitted only as a type: the semantics has the type;
* a method: its body in `Assembly.impls.method` at the class that owns it in CPython's MRO, whose
  table in the semantics holds the name;
* a data attribute: most have no key in `Impls`, since `Proto.builtinGetsetGet` reads them, so the
  semantics reads each one on a sample value, which must give what CPython 3.12 gives: a value of
  the same class, or an exception of the same class;
* a member of a module: the semantics imports it from its model of the module.

Some entries have no body yet, and a missing body is a gap: the semantics stops there with no
result. Each of them is a known exception, by name, with where the semantics stops (`Gap`) and its
reason (`knownExceptions`). A known exception excuses only that gap of its entry: a gap at making a
data attribute's sample doesn't count as a gap at its read, and nothing excuses a result or an
exception that differs from CPython's, a fault or a missing sample. The test prints every failure
that no known exception excuses, and every known exception that no failure matches.
-/

namespace StrataPython.Admission.LibraryTest

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn StrataPython.Dyn.Sem

/-- Where the semantics stops with a gap on an entry of the list. -/
inductive Gap where
  /-- At the entry itself: the semantics has no built-in, type, table entry or body for it. -/
  | body
  /-- At making the sample value of a data attribute, so that the read is never reached. -/
  | sample
  /-- At the read of a data attribute on its sample. -/
  | read
  /-- At the import of a module's member. -/
  | «import»
  deriving BEq, Repr

/-- Where the gap `g` is, in words. -/
def Gap.describe : Gap → String
  | .body => "at the entry"
  | .sample => "at making the sample"
  | .read => "at the read"
  | .import => "at the import"

/-- What an entry of the list gives that its check doesn't accept: a gap, or a wrong outcome, i.e.
a result or an exception that differs from CPython's, a fault, or a missing sample. -/
inductive EntryOutcome where
  | gap (place : Gap)
  | wrong
  deriving BEq, Repr

/-- An entry of the list that fails its check: its name, its outcome, and what the check found. -/
structure Failure where
  name : String
  outcome : EntryOutcome
  detail : String

/-- The built-in type whose name is `n`, if the semantics has one. -/
def typeNamed? (n : String) : Option Builtin :=
  Builtin.allConstants.find? fun b => b.info.kind == .type && b.info.name == n

/-- The first class along the MRO of `t` whose own table holds `name`. -/
def mroOwner? (t : Builtin) (name : String) : Option Builtin :=
  t.info.mro.find? fun u => u.ownNames.any (·.1 == name)

/-- The functions of the list without a body. -/
def functionFailures : List Failure :=
  Admission.admittedFunctions.filterMap fun c =>
    match Builtin.ofName? c.name with
    | none => some ⟨c.name, .gap .body, "the semantics has no built-in of this name"⟩
    | some b =>
      if (Assembly.impls.function b).isSome then none else some ⟨c.name, .gap .body, "no body"⟩

/-- The callable classes of the list whose `tp_new` or `__init__` has no body. -/
def classFailures : List Failure :=
  Admission.admittedCallableClasses.filterMap fun c =>
    match Builtin.ofName? c.name with
    | none => some ⟨c.name, .gap .body, "the semantics has no built-in of this name"⟩
    | some t =>
      if t.info.kind != .type then some ⟨c.name, .wrong, "not a type in the semantics"⟩ else
      let missing := [("__new__", "tp_new"), ("__init__", "__init__")].filterMap fun (n, key) =>
        match mroOwner? t n with
        | none => some s!"no class of its MRO has {n}"
        | some u =>
          if (Assembly.impls.method u key).isSome then none
          else some s!"{u.info.name}.{key} has no body"
      if missing.isEmpty then none else some ⟨c.name, .gap .body, ", ".intercalate missing⟩

/-- The classes of the list admitted only as types that the semantics doesn't have. -/
def typeOnlyFailures : List Failure :=
  Admission.typeOnlyClasses.filterMap fun (n, _) =>
    if (typeNamed? n).isSome then none
    else some ⟨n, .gap .body, "the semantics has no type of this name"⟩

/-- The methods of the list without a body at their owner. -/
def methodFailures : List Failure :=
  Admission.admittedMethods.filterMap fun e =>
    let key := s!"{e.owner}.{e.name}"
    match typeNamed? e.owner with
    | none => some ⟨key, .gap .body, s!"the semantics has no type {e.owner}"⟩
    | some t =>
      if !t.ownNames.any (·.1 == e.name) then
        some ⟨key, .gap .body, s!"the semantics' table of {e.owner} doesn't hold {e.name}"⟩
      else if (Assembly.impls.method t e.name).isSome then none
      else some ⟨key, .gap .body, "no body"⟩

/-- The instructions that make `%x.0` as the call of the builtin `f` on the IR values `args` and
the keyword arguments `kwargs`. -/
def callIR (f : String) (args : List String) (kwargs : List (String × String) := []) : String :=
  let argLines := args.zipIdx.map fun (a, i) => s!"%a.{i} : py.Value = {a}"
  let kwLines := kwargs.zipIdx.flatMap fun ((k, v), i) =>
    [s!"%kn.{i} : py.Value = py.strLit({repr k})", s!"%kv.{i} : py.Value = {v}"]
  let tuple := ", ".intercalate (args.zipIdx.map fun (_, i) => s!"%a.{i}")
  let kw := ", ".intercalate (kwargs.zipIdx.map fun (_, i) => s!"%kn.{i}, %kv.{i}")
  "\n".intercalate ([s!"%f.0 : py.Value = py.loadGlobal(\"m\", {repr f}) ^err.0()"] ++ argLines ++
    kwLines ++
    [if args.isEmpty then "%t.0 : py.Value = py.mkTuple"
     else s!"%t.0 : py.Value = py.mkTuple({tuple})",
     if kwargs.isEmpty then "%k.0 : py.Value = py.mkKwargs"
     else s!"%k.0 : py.Value = py.mkKwargs({kw})",
     "%x.0 : py.Value = py.call(%f.0, %t.0, %k.0) ^err.0()"])

/-- A `str` literal of the IR. -/
def str (s : String) : String := s!"py.strLit({repr s})"

/-- An `int` literal of the IR. -/
def int (i : Int) : String := s!"py.intLit({i})"

/-- The sample of each data attribute `(owner, name)` of the list: the instructions that make a
value `%x.0` whose class reaches the attribute along its MRO, and what the read gives on it under
CPython 3.12: `.ok t` for a value of the class `t`, `.error t` for an exception of the class `t`. -/
def dataSamples : List ((String × String) × String × Except String String) :=
  let unicodeErr (e obj objCls : String) :
      List ((String × String) × String × Except String String) :=
    let ir := callIR e [str "utf-8", obj, int 0, int 1, str "r"]
    [((e, "encoding"), ir, .ok "str"), ((e, "end"), ir, .ok "int"), ((e, "object"), ir, .ok objCls),
     ((e, "reason"), ir, .ok "str"), ((e, "start"), ir, .ok "int")]
  let osErr := callIR "OSError" [int 2, str "msg", str "f", "py.noneLit", str "g"]
  (["real", "imag", "numerator", "denominator"].map fun n =>
    (("int", n), "%x.0 : py.Value = py.intLit(3)", .ok "int")) ++
  (["real", "imag"].map fun n =>
    (("float", n), "%x.0 : py.Value = py.floatLit(1.5)", .ok "float")) ++
  (["real", "imag"].map fun n => (("complex", n), callIR "complex" [int 1, int 2], .ok "float")) ++
  (["start", "stop", "step"].map fun n =>
    (("range", n), callIR "range" [int 1, int 7, int 2], .ok "int")) ++
  [(("BaseException", "args"), callIR "BaseException" [str "a"], .ok "tuple"),
   (("SystemExit", "code"), callIR "SystemExit" [int 2], .ok "int"),
   (("AttributeError", "name"),
     callIR "AttributeError" [str "m"] [("name", str "n"), ("obj", int 1)], .ok "str"),
   (("AttributeError", "obj"),
     callIR "AttributeError" [str "m"] [("name", str "n"), ("obj", int 1)], .ok "int"),
   (("NameError", "name"), callIR "NameError" [str "m"] [("name", str "n")], .ok "str"),
   (("StopIteration", "value"), callIR "StopIteration" [int 5], .ok "int")] ++
  unicodeErr "UnicodeEncodeError" (str "x") "str" ++
  unicodeErr "UnicodeDecodeError" "py.bytesLit(\"x\")" "bytes" ++
  [(("OSError", "characters_written"), osErr, .error "AttributeError"),
   (("OSError", "errno"), osErr, .ok "int"), (("OSError", "filename"), osErr, .ok "str"),
   (("OSError", "filename2"), osErr, .ok "str"), (("OSError", "strerror"), osErr, .ok "str")]

/-- The run of `body` after the instructions `ir`, as the function `main` that returns `%v.0` or
the exception it raises: the result, `none` for a gap, and an error for a fault. -/
def runSample (ir body : String) :
    IO (Except String (Option (Option Value × Exec.Ran PySem.model.at))) := do
  let pre := "\n".intercalate ((ir.splitOn "\n").map ("      " ++ ·))
  let text := s!"module m \{
  func @m.main() -> py.Value \{
    entry.0():
{pre}
{body}
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"
  match ← Module.read Py.env text "t.dyn" with
  | .error e => return .error s!"read: {e}"
  | .ok m => return Id.run <| ExceptT.run (m := Id) do
    let o := runModule PySem.model m (.str (.str .base "m") "main") #[] 1000
    match o.result with
    | .fault (.gap _) => return none
    | .fault f => throw s!"fault: {repr f}"
    | .ok _ => return some (o.read? Value, o)

/-- What `%v.0` holds after `ir` and `body`: `some (.ok t)` for a value of the class `t`, read with
the attribute protocol of the rules; `some (.error t)` for an exception of the class `t` that the
run raises; `none` for a gap; and an error for a fault. -/
def outcome (ir body : String) : IO (Except String (Option (Except String String))) := do
  match ← runSample ir body with
  | .error e => return .error e
  | .ok none => return .ok none
  | .ok (some (r, o)) =>
    if let some (.obj id) := r then
      if let some { cls, payload := .exc _, .. } := o.snapshot.world.store.get? id then
        return .ok (some (.error (match cls with | .builtin b => b.info.name | c => reprStr c)))
    let name := body.replace "%v.0" "%got.0" ++
      "\n      %c.0 : py.Value = py.attr(%got.0, \"__class__\") ^err.0()" ++
      "\n      %v.0 : py.Value = py.attr(%c.0, \"__name__\") ^err.0()"
    match ← runSample ir name with
    | .error e => return .error e
    | .ok none => return .ok none
    | .ok (some (some (.str t), _)) => return .ok (some (.ok t.s))
    | .ok (some _) => return .error "a class name that is not a str"

/-- The data attributes of the list whose read on their sample doesn't give what it gives under
CPython 3.12: a gap at making the sample or at the read, or a wrong outcome (a value or an
exception whose class differs from what the read gives under CPython 3.12, a fault, or no
sample). -/
def dataFailures : IO (List Failure) := do
  let mut out := []
  for e in Admission.admittedDataAttrs do
    let key := s!"{e.owner}.{e.name}"
    let some (_, ir, cls) := dataSamples.find? (·.1 == (e.owner, e.name)) |
      out := out ++ [⟨key, .wrong, "no sample"⟩]; continue
    -- The sample itself must be made, so that a gap below is the read's.
    match ← outcome ir "      %v.0 : py.Value = py.attr(%x.0, \"__class__\") ^err.0()" with
    | .ok (some (.ok "type")) => pure ()
    | .ok (some (.ok c)) =>
      out := out ++ [⟨key, .wrong, s!"making the sample gives a {c}"⟩]; continue
    | .ok (some (.error c)) =>
      out := out ++ [⟨key, .wrong, s!"making the sample raises {c}"⟩]; continue
    | .ok none =>
      out := out ++ [⟨key, .gap .sample, "making the sample stops with a gap"⟩]; continue
    | .error m => out := out ++ [⟨key, .wrong, s!"making the sample: {m}"⟩]; continue
    match ← outcome ir s!"      %v.0 : py.Value = py.attr(%x.0, {repr e.name}) ^err.0()" with
    | .ok (some r) =>
      let same := match r, cls with
        | .ok a, .ok b | .error a, .error b => a == b
        | _, _ => false
      if !same then
        let describe : Except String String → String
          | .ok c => s!"gives a {c}"
          | .error c => s!"raises {c}"
        out := out ++
          [⟨key, .wrong, s!"the read {describe r} in the semantics but {describe cls} in CPython"⟩]
    | .ok none => out := out ++ [⟨key, .gap .read, "the read stops with a gap"⟩]
    | .error m => out := out ++ [⟨key, .wrong, m⟩]
  return out

/-- The members of the list's modules that the semantics doesn't import from a model. -/
def memberFailures : IO (List Failure) := do
  let mut out := []
  for (m, ms) in Admission.stdlibMembers do
    for (n, _) in ms do
      match ← outcome "" s!"      %v.0 : py.Value = py.importFrom({repr m}, {repr n}) ^err.0()" with
      | .ok (some (.ok _)) => pure ()
      | .ok (some (.error c)) => out := out ++ [⟨s!"{m}.{n}", .wrong, s!"the import raises {c}"⟩]
      | .ok none => out := out ++ [⟨s!"{m}.{n}", .gap .import, "the import stops with a gap"⟩]
      | .error e => out := out ++ [⟨s!"{m}.{n}", .wrong, e⟩]
  return out

/-- The entries of the list that have no body in the semantics yet, by name, each with where the
semantics stops and its reason. -/
def knownExceptions : List (String × Gap × String) :=
  [("id", .body, "the semantics has no body for id yet")] ++
  (["send", "throw", "close"].map fun n =>
    (s!"generator.{n}", .body, "the semantics has no generator values")) ++
  (["capitalize", "lower", "upper", "title", "swapcase", "isalnum", "isalpha", "isascii",
    "isdigit", "islower", "isspace", "istitle", "isupper", "hex", "strip", "lstrip", "rstrip",
    "find", "rfind", "index", "rindex", "count", "ljust", "rjust", "center", "partition",
    "rpartition", "split", "rsplit", "splitlines", "zfill", "expandtabs", "replace",
    "removeprefix", "removesuffix", "startswith", "endswith", "decode", "join", "translate",
    "fromhex", "maketrans"].map fun n =>
      (s!"bytes.{n}", .body, "the semantics has no bodies for the methods of bytes yet")) ++
  (["real", "imag", "numerator", "denominator"].map fun n =>
    (s!"int.{n}", .read, "the semantics doesn't read the data attributes of int yet")) ++
  (["real", "imag"].map fun n =>
    (s!"float.{n}", .read, "the semantics doesn't read the data attributes of float yet")) ++
  (["real", "imag"].map fun n =>
    (s!"complex.{n}", .sample, "the semantics has no complex values")) ++
  (["start", "stop", "step"].map fun n =>
    (s!"range.{n}", .read, "the semantics doesn't read the data attributes of range yet")) ++
  (["Literal", "Annotated", "Never", "NoReturn"].map fun n =>
    (s!"typing.{n}", .import, "the semantics' model of typing stops with a gap on this name")) ++
  (["argv", "version", "version_info", "hexversion", "platform", "byteorder", "executable",
    "maxsize", "maxunicode", "flags", "float_info", "int_info", "hash_info", "getrecursionlimit",
    "get_int_max_str_digits"].map fun n =>
      (s!"sys.{n}", .import, "the semantics has no model of the module sys")) ++
  (["loads", "dumps", "JSONDecodeError"].map fun n =>
    (s!"json.{n}", .import, "the semantics has no model of the module json"))

/-- The failures that no known exception of `known` excuses, and the known exceptions that no
failure matches. A known exception excuses a failure of its entry only when the failure is a gap
where the exception says, so it never excuses a wrong outcome. -/
def unmatched (failures : List Failure) (known : List (String × Gap × String)) :
    List Failure × List (String × Gap × String) :=
  let excuses (k : String × Gap × String) (f : Failure) := f.name == k.1 && f.outcome == .gap k.2.1
  (failures.filter fun f => !known.any (excuses · f),
   known.filter fun k => !failures.any (excuses k))

/-- The names of `unmatched`'s two lists. -/
private def unmatchedNames (failures : List Failure) (known : List (String × Gap × String)) :
    List String × List String :=
  let (fs, ks) := unmatched failures known
  (fs.map (·.name), ks.map (·.1))

-- A known exception excuses the gap where it says, and nothing else of its entry: a gap at making
-- the sample instead of at the read, or a read that gives a value of another class, is reported,
-- and the exception is stale.
#guard unmatchedNames [⟨"int.real", .gap .read, "the read stops with a gap"⟩]
  [("int.real", .read, "r")] == ([], [])
#guard unmatchedNames [⟨"int.real", .gap .sample, "making the sample stops with a gap"⟩]
  [("int.real", .read, "r")] == (["int.real"], ["int.real"])
#guard unmatchedNames
  [⟨"int.real", .wrong, "the read gives a str in the semantics but gives a int in CPython"⟩]
  [("int.real", .read, "r")] == (["int.real"], ["int.real"])
#guard unmatchedNames [⟨"int.real", .wrong, "no sample"⟩] [] == (["int.real"], [])

/-- The failures that aren't known exceptions, and the known exceptions that no failure matches. -/
def report : IO Unit := do
  let failures := functionFailures ++ classFailures ++ typeOnlyFailures ++ methodFailures ++
    (← dataFailures) ++ (← memberFailures)
  let (unknown, stale) := unmatched failures knownExceptions
  IO.println s!"failures that aren't known exceptions: {unknown.length}"
  for f in unknown do IO.println s!"  {f.name}: {f.detail}"
  IO.println s!"known exceptions that no failure matches: {stale.length}"
  for (k, g, _) in stale do IO.println s!"  {k}: a gap {g.describe}"
  IO.println s!"known exceptions: {knownExceptions.length}"

/-- info: failures that aren't known exceptions: 0
known exceptions that no failure matches: 0
known exceptions: 79 -/
#guard_msgs in
#eval report

end StrataPython.Admission.LibraryTest
