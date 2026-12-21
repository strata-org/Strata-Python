/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataPython.Dyn.Sem.Table
import StrataDyn.DDMRead
import StrataPython.Dyn.Sem.Run
import StrataPython.Dyn.PyCoreEnv.Table
-- The `#guard`s and `#eval`s below run as compiled code.
meta import StrataPython.Dyn.Sem.Table
meta import StrataDyn.DDMRead
meta import StrataPython.Dyn.Sem.Run
meta import StrataPython.Dyn.PyCoreEnv.Table

set_option autoImplicit false

/-!
# The classes of a run's model modules

The check of a run's classes, and the start's world: each class made once, kept under its key,
with the base `object`, and its row of methods, each by its adapter. Twins of the start's world,
with a row emptied, two rows swapped, a method's object swapped and the rows of another set, fail
the check of the rows (`startClassBinds`). A defaulted function object is not a plain adapter,
even with the same index and no captures, in either an attribute or a method row. The typed class
test reads a model module's class from
the rows only, and the typed tests read the registered facts of the run's classes and their
instances. On an instance, a read of a declared method gives the method of its adapter bound to the
instance, and a call of it calls the adapter with the instance first; identity answers for the
class and its instances alike, each identical to itself and to nothing else; every other look at
the class or an instance stops with a gap, and so does the trace's render of one.
-/

namespace StrataPython.Dyn.Sem.ModelStartClassesTest

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn StrataPython.Dyn.Sem

/-- The attribute or method `n`, whose adapter is the function `ad_<n>` of the adapters' module. -/
def attr (n : String) : ModelAttr := ⟨n, s!"ad_{n}"⟩

/-- The class `n` with the base `base` and the methods `ms`, each with the adapter `ad_<n>_<m>`. -/
def cls (n : String) (base : Option (String × String) := none) (ms : List String := []) :
    RunModelClass :=
  { name := n, base, methods := (ms.map fun m => ⟨m, s!"ad_{n}_{m}"⟩).toArray }

/-- `boto3` with `client` and the class `Session`, with `client` and `resource`; `botocore.client`
with `DynamoDB`, with no method, and `EC2`, with `describe_regions`. -/
def models : RunModels where
  modules := #[("boto3", #[attr "client"]), ("botocore", #[]), ("botocore.client", #[])]
  classes := #[("boto3", #[cls "Session" none ["client", "resource"]]),
    ("botocore.client", #[cls "DynamoDB", cls "EC2" none ["describe_regions"]])]

/-! ## The check -/

#guard models.check matches .ok ()

/-- The message of the check's refusal of `rm`, if it refuses it. -/
def refusal (rm : RunModels) : Option String :=
  match rm.check with
  | .error msg => some msg
  | .ok () => none

/-- `models` with the classes `cs`. -/
def withClasses (cs : ModelClasses) : RunModels := { models with classes := cs }

-- The classes' modules and each module's classes are sorted, with no name twice.
#guard refusal (withClasses models.classes.reverse) ==
  some "the classes' modules are not sorted by name, or a module is listed twice"
#guard refusal (withClasses #[("boto3", #[cls "B", cls "A"])]) ==
  some "the classes of the model module boto3 are not sorted by name, or one is listed twice"
#guard refusal (withClasses #[("boto3", #[cls "A", cls "A"])]) ==
  some "the classes of the model module boto3 are not sorted by name, or one is listed twice"
-- A class belongs to a model module.
#guard refusal (withClasses #[("s3", #[cls "A"])]) == some "the classes of s3 belong to no model module"
-- A class's name is an ASCII identifier, no dunder, and names no attribute or submodule of its
-- module.  Python's identifiers are more: `π` is one, refused here as no ASCII identifier.
#guard refusal (withClasses #[("boto3", #[cls "a.b"])]) ==
  some "the class 'a.b' of the model module boto3 is not an ASCII identifier"
#guard refusal (withClasses #[("boto3", #[cls "1A"])]) ==
  some "the class '1A' of the model module boto3 is not an ASCII identifier"
#guard refusal (withClasses #[("boto3", #[cls "π"])]) ==
  some "the class 'π' of the model module boto3 is not an ASCII identifier"
#guard refusal (withClasses #[("boto3", #[cls "__A__"])]) ==
  some "the class boto3.__A__ is a dunder, which names no model class"
#guard refusal (withClasses #[("boto3", #[cls "client"])]) ==
  some "the class boto3.client is also an attribute of boto3"
#guard refusal (withClasses #[("botocore", #[cls "client"])]) == some "the class botocore.client is a model module"
-- A base is `object`, not a class of the set, before or after it.
#guard refusal (withClasses #[("boto3", #[cls "A", cls "B" (some ("boto3", "A"))])]) ==
  some "the base boto3.A of the class boto3.B is not object, the only base a class of the run takes"
#guard refusal (withClasses #[("boto3", #[cls "A" (some ("boto3", "B")), cls "B"])]) ==
  some "the base boto3.B of the class boto3.A is not object, the only base a class of the run takes"
-- A base's names, which nothing else checks, are escaped: the refusal stays one line.
#guard refusal (withClasses #[("boto3", #[cls "A" (some ("a\nb", "c\u2028d"))])]) ==
  some "the base a\\x0ab.c\\u2028d of the class boto3.A is not object, the only base a class of \
    the run takes"
#guard (refusal (withClasses #[("boto3", #[cls "A" (some ("a\nb", "c\u2028d"))])])).all
  ModelModules.oneLine
-- Methods are sorted identifiers with no name twice, none a dunder.
#guard refusal (withClasses #[("boto3", #[cls "A" none ["b", "a"]])]) ==
  some "the methods of the class boto3.A are not sorted by name, or one is listed twice"
#guard refusal (withClasses #[("boto3", #[cls "A" none ["a", "a"]])]) ==
  some "the methods of the class boto3.A are not sorted by name, or one is listed twice"
#guard refusal (withClasses #[("boto3", #[cls "A" none ["a-b"]])]) ==
  some "the method name 'a-b' of the class boto3.A is not an ASCII identifier"
#guard refusal (withClasses #[("boto3", #[cls "A" none ["__call__"]])]) ==
  some "the method boto3.A.__call__ is a dunder, which no adapter gives"
-- A method's adapter name is one line, as an attribute's is, so that its refusal stays one line.
#guard refusal (withClasses #[("boto3", #[{ name := "A", methods := #[⟨"m", "ad\tA"⟩] }])]) ==
  some "the adapter name \"ad\\tA\" of the method boto3.A.m holds a control character or a line \
    separator"
-- A model module's name is a dotted name of ASCII identifiers, a subset of Python's: `café` is a
-- Python module name, refused here.
#guard refusal { modules := #[("boto-3", #[])] } ==
  some "the model module name 'boto-3' is not an ASCII dotted name of identifiers"
#guard refusal { modules := #[("café", #[])] } ==
  some "the model module name 'café' is not an ASCII dotted name of identifiers"

-- A class's module is no module of the library's classes, nor below one, by its dotted parts.
#guard libraryClash? "types" == some "the classes of types could take the keys of the library's classes of types"
#guard libraryClash? "types.A" == some "the classes of types.A could take the keys of the library's classes of types"
#guard libraryClash? "typing.sub" ==
  some "the classes of typing.sub could take the keys of the library's classes of typing"
#guard libraryClash? "collections" ==
  some "the classes of collections could take the keys of the library's classes of collections"
#guard libraryClash? "typesA" == none
#guard libraryClash? "botocore.client" == none
-- The guard reads the registry: a module of no library class is none of its modules.
#guard libraryClassModules.contains "dataclasses" && libraryClassModules.contains "types"

/-! ## The start's world -/

/-- The function `f` of the adapters' module that returns its arguments, with Python's calling
convention. -/
def echo (f : String) : String :=
  s!"  func @|{ModelModules.adapters}.{f}|(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) \{
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%args.0)
      ret(%r.0)
  }
"

/-- A module with the adapters `adapters` and the functions `extra`, whose `@m.main` returns
`None`. -/
def prog (adapters : List String) (extra : String := "") : String :=
  s!"module m \{
{String.join (adapters.map echo)}{extra}  func @m.main() -> py.Value \{
    entry.0():
      %v.0 : py.Value = py.noneLit
      ret(%v.0)
  }
}"

/-- The adapters of `models`. -/
def adapters : List String := models.adapters

/-- The prepared module `text` and the world that the start makes for it with `rm`, or why there is
none. -/
def started (text : String) (rm : RunModels := models) :
    IO (Except String ((_ : LModule PySem.model.at) × World Run)) := do
  match ← Module.read Py.env text "t.dyn" with
  | .error e => return .error s!"read: {e}"
  | .ok m => match prepare PySem.model m (.str (.str .base "m") "main") with
    | .error f => return .error s!"fault: {repr f}"
    | .ok ⟨lm, _, _⟩ => return (modelStart lm rm).map (⟨lm, ·⟩)

/-- Print what `k` makes of the start's world for `text` and `rm`, or why there is none. -/
def withStart (text : String) (rm : RunModels := models)
    (k : LModule PySem.model.at → World Run → String) : IO Unit := do
  match ← started text rm with
  | .error e => IO.println e
  | .ok ⟨lm, w⟩ => IO.println (k lm w)

/-- `w` with its model table's classes `f` of the start's. -/
def withRows (w : World Run) (f : Array ModelClassRow → Array ModelClassRow) : World Run :=
  { w with modules := { w.modules with models := { w.modules.models with classes := f w.modules.models.classes } } }

/-- The rows of `w`: each class's module, name and methods. -/
def rowsText (w : World Run) : String :=
  ", ".intercalate (w.modules.models.classes.toList.map fun r =>
    s!"{r.module}.{r.name} [{", ".intercalate (r.methods.toList.map (·.1))}]")

/-- info: boto3.Session [client, resource], botocore.client.DynamoDB [], botocore.client.EC2 [describe_regions] -/
#guard_msgs in
#eval withStart (prog adapters) models fun _ w => rowsText w

/-- `rs` with the objects of the methods of row `i` in reverse order, each name kept. -/
def swapMethods (i : Nat) (rs : Array ModelClassRow) : Array ModelClassRow :=
  rs.modify i fun r =>
    { r with methods := ((r.methods.toList.zip r.methods.toList.reverse).map fun ((n, _), (_, id)) =>
        (n, id)).toArray }

/-- `models` with a class `S3` of `botocore.client` too. -/
def otherSet : RunModels :=
  withClasses #[("boto3", #[cls "Session" none ["client", "resource"]]),
    ("botocore.client", #[cls "DynamoDB", cls "EC2" none ["describe_regions"], cls "S3"])]

-- The start's world holds the classes as their rows say; with `EC2`'s methods emptied, two rows
-- swapped, `Session`'s methods' objects swapped, or for another set, it doesn't.
/-- info: true false false false false -/
#guard_msgs in
#eval withStart (prog adapters) models fun lm w =>
  let ok := startClassBinds (adapterIndex lm) models
  s!"{ok w} {ok (withRows w (·.modify 2 fun r => { r with methods := #[] }))} \
    {ok (withRows w (·.reverse))} {ok (withRows w (swapMethods 0))} \
    {startClassBinds (adapterIndex lm) otherSet w}"

-- Change only the stored function code from plain to default-taking, preserving its index.
/-- info: plain: (true, true); defaulted attribute: (false, true); defaulted method: (true, false) -/
#guard_msgs in
#eval show IO Unit from do
  let ⟨lm, w⟩ ← IO.ofExcept (← started (prog adapters))
  let index := adapterIndex lm
  let defaulted (name : String) (id : ObjId) : IO (World Run) := do
    let some o := w.store.get? id | throw (.userError "no adapter object")
    let .func fn := o.payload | throw (.userError "not a function")
    let .plain f := fn.code | throw (.userError "not plain")
    let code : FnRef Run [Value, Value, Value, Value] (Except Value Value) := ⟨⟨f.idx, 0, trivial⟩⟩
    let other := { o with payload := .func { fn with code := .withDefaults code .none .none } }
    unless isAdapterObj index name o && !isAdapterObj index name other do
      throw (.userError s!"adapter object check for {name}")
    return { w with store := ⟨w.store.objs.modify id (fun _ => other)⟩ }
  let some attrRow := w.modules.models.attrs[0]? | throw (.userError "no attribute")
  let Value.model _ _ a := attrRow.2.2 | throw (.userError "not a model attribute")
  let some ec2 := w.modules.models.classRow? "botocore.client" "EC2" | throw (.userError "no EC2")
  let some m := ec2.methods.toList.lookup "describe_regions" | throw (.userError "no method")
  let binds (v : World Run) := (startBinds index models v, startClassBinds index models v)
  IO.println s!"plain: {binds w}; defaulted attribute: {binds (← defaulted "ad_client" a)}; \
    defaulted method: {binds (← defaulted "ad_EC2_describe_regions" m)}"

-- With no classes, the start makes no row, and its world binds the attributes as before.
/-- info: [] true -/
#guard_msgs in
#eval withStart (prog adapters) (withClasses #[]) fun lm w =>
  s!"{rowsText w |>.splitOn ", " |>.filter (· != "")} {startBinds (adapterIndex lm) (withClasses #[]) w}"

/-- The run's start for the module `text` with the model modules `rm`: `started`, or the refusal's
line. -/
def startLine (text : String) (rm : RunModels := models) : IO String := do
  let main : Name := .str (.str .base "m") "main"
  match ← Module.read Py.env text "t.dyn" with
  | .error e => return s!"read: {e}"
  | .ok m => match hp : prepare PySem.model m main with
    | .error f => return s!"fault: {repr f}"
    | .ok ⟨_, hw, _⟩ => return match startRun m (link_of_prepare hp) hw rm main 1000 with
      | .error line => line
      | .ok _ => "started"

/-- A function of the module `<x>`, whose name starts as a key of a model's class does. -/
def reservedFn : String := "  func @|<x>.f|() -> py.Value {
    entry.0():
      %v.0 : py.Value = py.noneLit
      ret(%v.0)
  }
"

/-- info: started -/
#guard_msgs in
#eval do IO.println (← startLine (prog adapters))

-- A module of the program whose name starts with `<`, a prefix the run keeps for the modules of
-- its model classes: refused, with classes only; a set whose groups of classes are all empty has
-- no class, and starts.
/-- info: --- refused model modules: the module <x> of the program has a name that starts with `<`, which the run keeps for the modules of its model classes -/
#guard_msgs in
#eval do IO.println (← startLine (prog adapters reservedFn))

/-- info: started -/
#guard_msgs in
#eval do IO.println (← startLine (prog adapters reservedFn) (withClasses #[]))

/-- info: started -/
#guard_msgs in
#eval do IO.println (← startLine (prog adapters reservedFn)
  (withClasses #[("boto3", #[]), ("botocore.client", #[])]))

-- A method's adapter that the module lacks.
/-- info: --- refused model modules: the adapter ad_EC2_describe_regions is no function of the adapters' module -/
#guard_msgs in
#eval do IO.println (← startLine (prog (adapters.filter (· != "ad_EC2_describe_regions"))))

-- A method's adapter that does not take Python's calling convention, as an attribute's may not.
/-- info: --- refused model modules: the adapter ad_EC2_describe_regions does not take Python's calling convention -/
#guard_msgs in
#eval do IO.println (← startLine (prog (adapters.filter (· != "ad_EC2_describe_regions"))
  "  func @|<model adapters>.ad_EC2_describe_regions|() -> py.Value {
    entry.0():
      %n.0 : py.Value = py.noneLit
      ret(%n.0)
  }
"))

-- A method with two extra value parameters takes defaults before its argument packs.
/-- info: --- refused model modules: the adapter ad_EC2_describe_regions has a default, which an adapter can't have yet -/
#guard_msgs in
#eval show IO Unit from do
  let method := "ad_EC2_describe_regions"
  let packs := "(%args.0 : py.Value, %kwargs.0 : py.Value)"
  let four := "(%defaults.0 : py.Value, %kwdefaults.0 : py.Value, %args.0 : py.Value, %kwargs.0 : py.Value)"
  IO.println (← startLine (prog (adapters.filter (· != method)) ((echo method).replace packs four)))

-- Classes with no model module are checked, not skipped as a run without model modules.
/-- info: --- refused model modules: the classes of boto3 belong to no model module -/
#guard_msgs in
#eval do IO.println (← startLine (prog adapters) { classes := models.classes })

-- A class's module that is a module of the library's classes.
/-- info: --- refused model modules: the classes of types could take the keys of the library's classes of types -/
#guard_msgs in
#eval do IO.println (← startLine (prog adapters) { modules := #[("types", #[])], classes := #[("types", #[cls "A"])] })

-- Its group of classes empty: no class, so no clash.
/-- info: started -/
#guard_msgs in
#eval do IO.println (← startLine (prog adapters) { modules := #[("types", #[])], classes := #[("types", #[])] })

/-! ## The typed class read

`pyc.typeIs` names its classes by `classDenoted`: a model's class `module.name` of a model module
is the run's class, from the start, before any import (`ec2`), and never the module's global,
which a program may bind (`poisoned`); a name that the module's classes don't declare names no
class. Each probe runs from the start's world with an instance of `EC2` and one of `DynamoDB`. -/

/-- The start's world for `models`, with an instance of each class of `botocore.client`, `EC2` and
`DynamoDB`, and their ids; or why there is none. -/
def instances : IO (Except String (World Run × ObjId × ObjId × ObjId)) := do
  match ← started (prog adapters) with
  | .error e => return .error e
  | .ok ⟨_, w⟩ =>
    let t := w.modules.models
    let some ec2 := t.classRow? "botocore.client" "EC2" | return .error "no EC2"
    let some ddb := t.classRow? "botocore.client" "DynamoDB" | return .error "no DynamoDB"
    let (st, e) := w.store.alloc ⟨.obj ec2.cls, none, #[], .plain⟩
    let (st, d) := st.alloc ⟨.obj ddb.cls, none, #[], .plain⟩
    return .ok ({ w with store := st }, e, d, ddb.cls)

/-- The function `@probe.{name}` of `v` (and `c`), which runs `body` and returns its value `%v.1`,
or what its steps of the edge `^err.0` raise. -/
def probeFn (name body : String) : String :=
  let err := if (body.splitOn "^err.0").length > 1 then
      "    err.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
"
    else ""
  s!"  func @probe.{name}(%v.0 : py.Value, %c.0 : py.Value) -> base.Except(py.Value, py.Value) \{
    entry.0(%v.0 : py.Value, %c.0 : py.Value):
{body}
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.1)
      ret(%r.0)
{err}  }
"

/-- Lines that set `%v.1` to `pyc.typeIs(x, classes)`. -/
def typeIsLines (x classes : String) : String :=
  s!"      %t.0 : base.Bool = pyc.typeIs({x}, {classes})
      %v.1 : py.Value = py.boolLit(%t.0)"

/-- Lines that bind the global `g` of the module `module` to `x`, in the module's namespace dict. -/
def bindGlobal (module g x : String) (k : Nat) : String :=
  s!"      %gd.{k} : py.Value = py.moduleDict(\"{module}\")
      %gk.{k} : py.Value = py.strLit(\"{g}\")
      %gs.{k} : base.Unit = py.setItem(%gd.{k}, %gk.{k}, {x}) ^err.0()
"

/-- The probes. -/
def probes : String := "module probe {\n" ++ String.join [
  probeFn "ec2" (typeIsLines "%v.0" "\"botocore.client.EC2\""),
  probeFn "either" (typeIsLines "%v.0" "\"botocore.client.DynamoDB\", \"botocore.client.EC2\""),
  probeFn "undeclared" (typeIsLines "%v.0" "\"botocore.client.S3\""),
  probeFn "dict" ("      %d.0 : pyc.DictRef = pyc.dictNew\n      %dv.0 : py.Value = pyc.dictVal(%d.0)\n" ++
    typeIsLines "%dv.0" "\"botocore.client.EC2\""),
  -- The global `EC2` of `botocore.client` bound to the class `%c.0`.
  probeFn "poisoned" (bindGlobal "botocore.client" "EC2" "%c.0" 0 ++ typeIsLines "%v.0" "\"botocore.client.EC2\""),
  -- The global `EC2` of `probe` bound to the class `%c.0`: a module of no model's class.
  probeFn "ordinary" (bindGlobal "probe" "EC2" "%c.0" 0 ++ typeIsLines "%v.0" "\"probe.EC2\""),
  probeFn "isInstanceObject"
    "      %b.0 : base.Bool = pyc.isInstanceObject(%v.0)\n      %v.1 : py.Value = py.boolLit(%b.0)",
  probeFn "isClass" "      %b.0 : base.Bool = pyc.isClass(%v.0)\n      %v.1 : py.Value = py.boolLit(%b.0)",
  probeFn "excMatch"
    "      %b.0 : base.Bool = pyc.excMatch(%v.0, \"Exception\")\n      %v.1 : py.Value = py.boolLit(%b.0)",
  probeFn "instanceClass"
    "      %k.0 : py.Value = pyc.instanceClass(%v.0)\n      %v.1 : py.Value = py.is(%k.0, %c.0)",
  probeFn "asDict" "      %d.0 : pyc.DictRef = pyc.asDict(%v.0)\n      %v.1 : py.Value = pyc.dictVal(%d.0)",
  probeFn "asList" "      %l.0 : pyc.ListRef = pyc.asList(%v.0)\n      %v.1 : py.Value = pyc.listVal(%l.0)"] ++ "}"

/-- The outcome of `@probe.{f}` of `v` and `c` from the world `w`, in the typed module `text`. -/
def runProbe (w : World Run) (f : String) (v c : Value) (text : String := probes) : IO String := do
  match ← Module.read PyCoreEnv.env text "probe.dyn" with
  | .error e => return s!"read: {e}"
  | .ok m => match prepare PyCoreSem.model m (.str (.str .base "probe") f) with
    | .error e => return s!"fault: {repr e}"
    | .ok ⟨_, hw, i⟩ =>
      let o : Outcome PyCoreSem.model :=
        runPrepared hw i #[PyCoreSem.model.arg v Run, PyCoreSem.model.arg c Run] 100000
          (fun _ => 0) ⟨{}, w⟩
      match o.result with
      | .fault (.failure msg) => return s!"failure {msg}"
      | .fault f => return faultLine f
      | .ok _ => match o.read? (Except Value Value) with
        | some (.ok v) => return renderOr (render o.snapshot.world v)
        | some (.error _) => return "raised"
        | none => return "no result"

/-- Each probe's outcome on the instances, one line each. -/
def typedRuns (twin : World Run → World Run := id) : IO Unit := do
  match ← instances with
  | .error e => IO.println e
  | .ok (w, e, d, ddbCls) =>
    let w := twin w
    for (f, v, c) in [("ec2", Value.obj e, Value.none), ("ec2", .obj d, .none), ("either", .obj e, .none),
        ("undeclared", .obj e, .none), ("dict", .none, .none), ("poisoned", .obj d, .obj ddbCls),
        ("ordinary", .obj d, .obj ddbCls), ("ordinary", .obj e, .obj ddbCls)] do
      IO.println s!"{f}: {← runProbe w f v c}"

/-- info: ec2: True
ec2: False
either: True
undeclared: failure pyc.typeIs: botocore.client.S3 names no class
dict: False
poisoned: False
ordinary: True
ordinary: False -/
#guard_msgs in
#eval typedRuns

/-- `w` with the objects of the rows of `EC2` and `DynamoDB` swapped. -/
def swapRows (w : World Run) : World Run :=
  withRows w fun rs => rs.map fun r =>
    match rs.find? (·.name == "EC2"), rs.find? (·.name == "DynamoDB") with
    | some e, some d => if r.name == "EC2" then { r with cls := d.cls }
      else if r.name == "DynamoDB" then { r with cls := e.cls } else r
    | _, _ => r

-- The test reads the rows: with them swapped, it answers by them.
/-- info: ec2: False
ec2: True
either: True
undeclared: failure pyc.typeIs: botocore.client.S3 names no class
dict: False
poisoned: True
ordinary: True
ordinary: False -/
#guard_msgs in
#eval typedRuns swapRows

-- With no rows, or without `EC2`'s, a model module's class names none.
/-- info: ec2: failure pyc.typeIs: botocore.client.EC2 names no class
ec2: failure pyc.typeIs: botocore.client.EC2 names no class
either: failure pyc.typeIs: botocore.client.DynamoDB names no class
undeclared: failure pyc.typeIs: botocore.client.S3 names no class
dict: failure pyc.typeIs: botocore.client.EC2 names no class
poisoned: failure pyc.typeIs: botocore.client.EC2 names no class
ordinary: True
ordinary: False -/
#guard_msgs in
#eval typedRuns (withRows · fun _ => #[])

/-- info: ec2: failure pyc.typeIs: botocore.client.EC2 names no class
ec2: failure pyc.typeIs: botocore.client.EC2 names no class
either: failure pyc.typeIs: botocore.client.EC2 names no class
undeclared: failure pyc.typeIs: botocore.client.S3 names no class
dict: failure pyc.typeIs: botocore.client.EC2 names no class
poisoned: failure pyc.typeIs: botocore.client.EC2 names no class
ordinary: True
ordinary: False -/
#guard_msgs in
#eval typedRuns (withRows · (·.filter (·.name != "EC2")))

-- The typed tests read the registered facts: an instance of a run's class is an instance object of
-- that class, and no dict or list. A registered class is a class object and cannot itself be
-- an exception. Testing its instance or an opaque SDK attribute as an exception still gaps.
/-- info: isInstanceObject: True
isInstanceObject: False
isClass: True
isClass: False
excMatch: False
excMatch: False
excMatch: --- gap a look at an instance of the model's class botocore.client.EC2, other than a read of a method it declares, is not modelled
excMatch: --- gap a use of the model attribute boto3.client other than a call is not modelled
instanceClass: True
asDict: failure pyc.asDict: the value is not of its class
asList: failure pyc.asList: the value is not of its class -/
#guard_msgs in
#eval do
  match ← instances with
  | .error e => IO.println e
  | .ok (w, e, _, _) =>
    let some ec2 := w.modules.models.classRow? "botocore.client" "EC2" | IO.println "no EC2"
    let some ("boto3", "client", client) := w.modules.models.attrs[0]? | IO.println "no boto3.client"
    for (f, v) in [("isInstanceObject", Value.obj e), ("isInstanceObject", .obj ec2.cls),
        ("isClass", .obj ec2.cls), ("isClass", .obj e), ("excMatch", .builtin .Exception),
        ("excMatch", .obj ec2.cls), ("excMatch", .obj e), ("excMatch", client),
        ("instanceClass", .obj e), ("asDict", .obj e), ("asList", .obj e)] do
      IO.println s!"{f}: {← runProbe w f v (.obj ec2.cls)}"

-- The global reader that a module of no model's class keeps: with `botocore.client` no model
-- module of the table, the poisoned global names the class it holds.
/-- info: poisoned: True -/
#guard_msgs in
#eval do
  match ← instances with
  | .error e => IO.println e
  | .ok (w, _, d, ddbCls) =>
    let w := { w with modules := { w.modules with models := { w.modules.models with modules := #[] } } }
    IO.println s!"poisoned: {← runProbe w "poisoned" (.obj d) (.obj ddbCls)}"

/-! ## The methods of an instance

A program meets an instance of a run's class as an SDK call's result; here the start's world holds
two instances of `EC2`, made by hand, and each probe takes them and the class. The adapter of
`describe_regions` returns its first argument, so that a probe compares it with `is`; that of
`describe_vpcs` returns its arguments, and that of `tag` its keyword arguments. -/

/-- The methods of `EC2`, each with the adapter `ad_EC2_<m>`: `describe_regions`, `describe_vpcs`
and `tag`, and `original`, `alias` and `twin`, which return the instance. `alias` has the adapter of
`original`, as an SDK class that binds one function under two names (`alias = original`) is
listed, and `twin` an adapter of its own that does the same, as a class with two such `def`s is. -/
def ec2Methods : Array ModelAttr :=
  #["alias", "describe_regions", "describe_vpcs", "original", "tag", "twin"].map fun n =>
    ⟨n, s!"ad_EC2_{if n == "alias" then "original" else n}"⟩

/-- `models` with the methods `ec2Methods` of `EC2`. -/
def methodModels : RunModels :=
  withClasses #[("botocore.client", #[cls "DynamoDB", { name := "EC2", methods := ec2Methods }])]

#guard methodModels.check matches .ok ()

/-- The adapter `f`, which returns `ret` after the lines `body`. -/
def adapterFn (f body ret : String) : String :=
  s!"  func @|{ModelModules.adapters}.{f}|(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) \{
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
{body}      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value]({ret})
      ret(%r.0)
  }
"

/-- The adapters of `methodModels`. -/
def methodAdapters : String := String.join [echo "ad_client",
  adapterFn "ad_EC2_describe_regions" "      %s.0 : py.Value = py.tupleGet(%args.0, 0)\n" "%s.0",
  adapterFn "ad_EC2_describe_vpcs" "" "%args.0", adapterFn "ad_EC2_tag" "" "%kwargs.0",
  adapterFn "ad_EC2_original" "      %s.0 : py.Value = py.tupleGet(%args.0, 0)\n" "%s.0",
  adapterFn "ad_EC2_twin" "      %s.0 : py.Value = py.tupleGet(%args.0, 0)\n" "%s.0"]

/-- The function `@m.{name}` of `x`, `y` and `c`, which runs `body` and returns its value `%v.1`,
or what its steps of the edge `^err.0` raise. -/
def methodFn (name body : String) : String :=
  let err := if (body.splitOn "^err.0").length > 1 then
      "    err.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
"
    else ""
  s!"  func @m.{name}(%x.0 : py.Value, %y.0 : py.Value, %c.0 : py.Value) -> base.Except(py.Value, py.Value) \{
    entry.0(%x.0 : py.Value, %y.0 : py.Value, %c.0 : py.Value):
{body}
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.1)
      ret(%r.0)
{err}  }
"

/-- Lines that call `f` with the positional arguments `args` and set `%v.{k}` to its result. -/
def callLines (f : String) (args : List String) (k : Nat) : String :=
  s!"      %t.{k} : py.Value = py.mkTuple{if args.isEmpty then "" else s!"({", ".intercalate args})"}
      %k.{k} : py.Value = py.mkKwargs
      %v.{k} : py.Value = py.call({f}, %t.{k}, %k.{k}) ^err.0()"

/-- The lines that read the attribute `n` of `x` into `%a.{k}`. -/
def attrLine (x n : String) (k : Nat) : String :=
  s!"      %a.{k} : py.Value = py.attr({x}, \"{n}\") ^err.0()"

/-- The lines that read the built-in `n` into `%b.{k}`. -/
def builtinLine (n : String) (k : Nat) : String :=
  s!"      %b.{k} : py.Value = py.loadGlobal(\"m\", \"{n}\") ^err.0()"

/-- `probe` of this Python and the functions it makes, translated by `lake exe pydyn dyn` from a
file `m.py`. CPython 3.12 compares two methods' functions before their instances, so with `which`
0 or 1, `Callable.__eq__` raises `ValueError`; with 2, two reads of one declared method are equal.

```python
def probe(x, which):
    class Callable:
        def __eq__(self, other):
            raise ValueError("called")

    class Owner:
        pass

    Owner.f = classmethod(Callable())
    if which == 0:
        return x.original == Owner.f
    if which == 1:
        return Owner.f != x.original
    return x.original == x.original
```
-/
def mixedFns : String := r#"  func @m.probe(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %x.0 : py.Value = py.undef("x")
      %x.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%x.0)
      %which.0 : py.Value = py.undef("which")
      %which.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%which.0)
      %Callable.0 : py.Value = py.undef("Callable")
      %Callable.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%Callable.0)
      %Owner.0 : py.Value = py.undef("Owner")
      %Owner.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%Owner.0)
      %x.1 : py.Value = py.undef("x")
      %which.1 : py.Value = py.undef("which")
      %defaults.0 : py.Value = py.mkTuple(%x.1, %which.1)
      %bound.0 : py.Value = py.bindArgs(%args.0, %kwargs.0, %defaults.0, "probe", 0, 2, false, false, "x", "which") ^propagate.0()
      %x.2 : py.Value = py.tupleGet(%bound.0, 0)
      %set.0 : base.Unit = base.refSet[py.Value](%x.cell.0, %x.2)
      %which.2 : py.Value = py.tupleGet(%bound.0, 1)
      %set.1 : base.Unit = base.refSet[py.Value](%which.cell.0, %which.2)
      jump ^start.0()
    start.0():
      %__build_class__.0 : py.Value = py.qualifiedRef("builtins", "__build_class__") ^propagate.0()
      %clo.0 : py.Value = py.mkClosure[[]](@|m.probe.Callable.<body>|, "<body>", "m")
      %str.0 : py.Value = py.strLit("Callable")
      %tuple.0 : py.Value = py.mkTuple(%clo.0, %str.0)
      %kwargs.1 : py.Value = py.mkKwargs
      %Callable.1 : py.Value = py.call(%__build_class__.0, %tuple.0, %kwargs.1) ^propagate.0()
      %set.2 : base.Unit = base.refSet[py.Value](%Callable.cell.0, %Callable.1)
      %__build_class__.1 : py.Value = py.qualifiedRef("builtins", "__build_class__") ^propagate.0()
      %clo.1 : py.Value = py.mkClosure[[]](@|m.probe.Owner.<body>|, "<body>", "m")
      %str.1 : py.Value = py.strLit("Owner")
      %tuple.1 : py.Value = py.mkTuple(%clo.1, %str.1)
      %kwargs.2 : py.Value = py.mkKwargs
      %Owner.1 : py.Value = py.call(%__build_class__.1, %tuple.1, %kwargs.2) ^propagate.0()
      %set.3 : base.Unit = base.refSet[py.Value](%Owner.cell.0, %Owner.1)
      %classmethod.0 : py.Value = py.loadGlobal("m", "classmethod") ^propagate.0()
      %Callable.2 : py.Value = base.refGet[py.Value](%Callable.cell.0)
      %Callable.3 : py.Value = py.requireDefined(%Callable.2, "Callable", "UnboundLocalError", "cannot access local variable 'Callable' where it is not associated with a value") ^propagate.0()
      %tuple.2 : py.Value = py.mkTuple
      %kwargs.3 : py.Value = py.mkKwargs
      %call.0 : py.Value = py.call(%Callable.3, %tuple.2, %kwargs.3) ^propagate.0()
      %tuple.3 : py.Value = py.mkTuple(%call.0)
      %kwargs.4 : py.Value = py.mkKwargs
      %call.1 : py.Value = py.call(%classmethod.0, %tuple.3, %kwargs.4) ^propagate.0()
      %Owner.2 : py.Value = base.refGet[py.Value](%Owner.cell.0)
      %Owner.3 : py.Value = py.requireDefined(%Owner.2, "Owner", "UnboundLocalError", "cannot access local variable 'Owner' where it is not associated with a value") ^propagate.0()
      %f.0 : base.Unit = py.setAttr(%Owner.3, "f", %call.1) ^propagate.0()
      %which.3 : py.Value = base.refGet[py.Value](%which.cell.0)
      %which.4 : py.Value = py.requireDefined(%which.3, "which", "UnboundLocalError", "cannot access local variable 'which' where it is not associated with a value") ^propagate.0()
      %int.0 : py.Value = py.intLit(0)
      %eq.0 : py.Value = py.eq(%which.4, %int.0) ^propagate.0()
      %cond.0 : base.Bool = py.truthy(%eq.0) ^propagate.0()
      branch(%cond.0) ^then.0() ^else.0()
    then.0():
      %x.3 : py.Value = base.refGet[py.Value](%x.cell.0)
      %x.4 : py.Value = py.requireDefined(%x.3, "x", "UnboundLocalError", "cannot access local variable 'x' where it is not associated with a value") ^propagate.0()
      %original.0 : py.Value = py.attr(%x.4, "original") ^propagate.0()
      %Owner.4 : py.Value = base.refGet[py.Value](%Owner.cell.0)
      %Owner.5 : py.Value = py.requireDefined(%Owner.4, "Owner", "UnboundLocalError", "cannot access local variable 'Owner' where it is not associated with a value") ^propagate.0()
      %f.1 : py.Value = py.attr(%Owner.5, "f") ^propagate.0()
      %eq.1 : py.Value = py.eq(%original.0, %f.1) ^propagate.0()
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%eq.1)
      ret(%ret.0)
    else.0():
      jump ^join.0()
    join.0():
      %which.5 : py.Value = base.refGet[py.Value](%which.cell.0)
      %which.6 : py.Value = py.requireDefined(%which.5, "which", "UnboundLocalError", "cannot access local variable 'which' where it is not associated with a value") ^propagate.0()
      %int.1 : py.Value = py.intLit(1)
      %eq.2 : py.Value = py.eq(%which.6, %int.1) ^propagate.0()
      %cond.1 : base.Bool = py.truthy(%eq.2) ^propagate.0()
      branch(%cond.1) ^then.1() ^else.1()
    then.1():
      %Owner.6 : py.Value = base.refGet[py.Value](%Owner.cell.0)
      %Owner.7 : py.Value = py.requireDefined(%Owner.6, "Owner", "UnboundLocalError", "cannot access local variable 'Owner' where it is not associated with a value") ^propagate.0()
      %f.2 : py.Value = py.attr(%Owner.7, "f") ^propagate.0()
      %x.5 : py.Value = base.refGet[py.Value](%x.cell.0)
      %x.6 : py.Value = py.requireDefined(%x.5, "x", "UnboundLocalError", "cannot access local variable 'x' where it is not associated with a value") ^propagate.0()
      %original.1 : py.Value = py.attr(%x.6, "original") ^propagate.0()
      %notEq.0 : py.Value = py.notEq(%f.2, %original.1) ^propagate.0()
      %ret.1 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%notEq.0)
      ret(%ret.1)
    else.1():
      jump ^join.1()
    join.1():
      %x.7 : py.Value = base.refGet[py.Value](%x.cell.0)
      %x.8 : py.Value = py.requireDefined(%x.7, "x", "UnboundLocalError", "cannot access local variable 'x' where it is not associated with a value") ^propagate.0()
      %original.2 : py.Value = py.attr(%x.8, "original") ^propagate.0()
      %x.9 : py.Value = base.refGet[py.Value](%x.cell.0)
      %x.10 : py.Value = py.requireDefined(%x.9, "x", "UnboundLocalError", "cannot access local variable 'x' where it is not associated with a value") ^propagate.0()
      %original.3 : py.Value = py.attr(%x.10, "original") ^propagate.0()
      %eq.3 : py.Value = py.eq(%original.2, %original.3) ^propagate.0()
      %ret.2 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%eq.3)
      ret(%ret.2)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
  func @|m.probe.Callable.<body>|(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    #[py.fields = []]
    #[py.bindings = [{name = "__eq__", binding = "def"}]]

    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      jump ^start.0()
    start.0():
      %int.0 : py.Value = py.intLit(0)
      %ns.0 : py.Value = py.getItem(%args.0, %int.0) ^propagate.0()
      %str.0 : py.Value = py.strLit("__name__")
      %__name__.0 : py.Value = py.undef("__name__")
      %__name__.1 : py.Value = py.getOptionalItem(%ns.0, %str.0, %__name__.0) ^propagate.0()
      %found.0 : base.Bool = py.isDefined(%__name__.1)
      branch(%found.0) ^join.0(%__name__.1) ^absent.0()
    absent.0():
      %__name__.2 : py.Value = py.loadGlobal("m", "__name__") ^propagate.0()
      jump ^join.0(%__name__.2)
    join.0(%__name__.3 : py.Value):
      %str.1 : py.Value = py.strLit("__module__")
      %store.0 : base.Unit = py.setItem(%ns.0, %str.1, %__name__.3) ^propagate.0()
      %str.2 : py.Value = py.strLit("probe.<locals>.Callable")
      %str.3 : py.Value = py.strLit("__qualname__")
      %store.1 : base.Unit = py.setItem(%ns.0, %str.3, %str.2) ^propagate.0()
      %clo.0 : py.Value = py.mkClosure[[]](@m.probe.Callable.__eq__, "__eq__", "m")
      %str.4 : py.Value = py.strLit("__eq__")
      %store.2 : base.Unit = py.setItem(%ns.0, %str.4, %clo.0) ^propagate.0()
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
  func @|m.probe.Owner.<body>|(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    #[py.fields = []]

    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      jump ^start.0()
    start.0():
      %int.0 : py.Value = py.intLit(0)
      %ns.0 : py.Value = py.getItem(%args.0, %int.0) ^propagate.0()
      %str.0 : py.Value = py.strLit("__name__")
      %__name__.0 : py.Value = py.undef("__name__")
      %__name__.1 : py.Value = py.getOptionalItem(%ns.0, %str.0, %__name__.0) ^propagate.0()
      %found.0 : base.Bool = py.isDefined(%__name__.1)
      branch(%found.0) ^join.0(%__name__.1) ^absent.0()
    absent.0():
      %__name__.2 : py.Value = py.loadGlobal("m", "__name__") ^propagate.0()
      jump ^join.0(%__name__.2)
    join.0(%__name__.3 : py.Value):
      %str.1 : py.Value = py.strLit("__module__")
      %store.0 : base.Unit = py.setItem(%ns.0, %str.1, %__name__.3) ^propagate.0()
      %str.2 : py.Value = py.strLit("probe.<locals>.Owner")
      %str.3 : py.Value = py.strLit("__qualname__")
      %store.1 : base.Unit = py.setItem(%ns.0, %str.3, %str.2) ^propagate.0()
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
  func @m.probe.Callable.__eq__(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %self.0 : py.Value = py.undef("self")
      %self.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%self.0)
      %other.0 : py.Value = py.undef("other")
      %other.cell.0 : base.Ref(py.Value) = base.refNew[py.Value](%other.0)
      %self.1 : py.Value = py.undef("self")
      %other.1 : py.Value = py.undef("other")
      %defaults.0 : py.Value = py.mkTuple(%self.1, %other.1)
      %bound.0 : py.Value = py.bindArgs(%args.0, %kwargs.0, %defaults.0, "probe.<locals>.Callable.__eq__", 0, 2, false, false, "self", "other") ^propagate.0()
      %self.2 : py.Value = py.tupleGet(%bound.0, 0)
      %set.0 : base.Unit = base.refSet[py.Value](%self.cell.0, %self.2)
      %other.2 : py.Value = py.tupleGet(%bound.0, 1)
      %set.1 : base.Unit = base.refSet[py.Value](%other.cell.0, %other.2)
      jump ^start.0()
    start.0():
      %ValueError.0 : py.Value = py.loadGlobal("m", "ValueError") ^propagate.0()
      %str.0 : py.Value = py.strLit("called")
      %tuple.0 : py.Value = py.mkTuple(%str.0)
      %kwargs.1 : py.Value = py.mkKwargs
      %call.0 : py.Value = py.call(%ValueError.0, %tuple.0, %kwargs.1) ^propagate.0()
      %exc.0 : py.Value = py.toException(%call.0) ^propagate.0()
      jump ^propagate.0(%exc.0)
    propagate.0(%exc.1 : py.Value):
      %exc.2 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.1)
      ret(%exc.2)
  }
"#

/-- The lines that set the module's `__name__`, which a class body reads, and call `probe(x,
which)` into `%v.1`. -/
def mixedLines (which : Nat) : String := "\n".intercalate [
  "      %name.0 : py.Value = py.strLit(\"m\")",
  "      %name.1 : py.Value = py.moduleDict(\"m\")",
  "      %name.3 : py.Value = py.strLit(\"__name__\")",
  "      %name.2 : base.Unit = py.setItem(%name.1, %name.3, %name.0) ^err.0()",
  "      %p.0 : py.Value = py.mkClosure[[]](@m.probe, \"probe\", \"m\")",
  s!"      %w.0 : py.Value = py.intLit({which})", "      %t.0 : py.Value = py.mkTuple(%x.0, %w.0)",
  "      %k.0 : py.Value = py.mkKwargs", "      %v.1 : py.Value = py.call(%p.0, %t.0, %k.0) ^err.0()"]

/-- The probes of the methods, each `(name, body)`. -/
def methodProbes : List (String × String) := [
  -- `x.describe_regions() is x`: the instance is the adapter's first argument.
  ("self", "\n".intercalate [attrLine "%x.0" "describe_regions" 0, callLines "%a.0" [] 0,
    "      %v.1 : py.Value = py.is(%v.0, %x.0)"]),
  -- A method saved from each instance calls its adapter with that instance.
  ("saved", "\n".intercalate [attrLine "%x.0" "describe_regions" 0, attrLine "%y.0" "describe_regions" 1,
    callLines "%a.1" [] 0, callLines "%a.0" [] 2, "      %i.0 : py.Value = py.is(%v.0, %y.0)",
    "      %i.1 : py.Value = py.is(%v.2, %x.0)", "      %v.1 : py.Value = py.mkTuple(%i.0, %i.1)"]),
  -- `x.describe_vpcs(1, 2)`: the instance once, then the arguments.
  ("args", "\n".intercalate ["      %n.1 : py.Value = py.intLit(1)", "      %n.2 : py.Value = py.intLit(2)",
    attrLine "%x.0" "describe_vpcs" 0, callLines "%a.0" ["%n.1", "%n.2"] 0, builtinLine "len" 0,
    callLines "%b.0" ["%v.0"] 3, "      %f.0 : py.Value = py.tupleGet(%v.0, 0)",
    "      %i.0 : py.Value = py.is(%f.0, %x.0)", "      %g.1 : py.Value = py.tupleGet(%v.0, 1)",
    "      %g.2 : py.Value = py.tupleGet(%v.0, 2)", "      %v.1 : py.Value = py.mkTuple(%v.3, %i.0, %g.1, %g.2)"]),
  -- `x.tag(k=3)`: the keyword arguments.
  ("kwargs", "\n".intercalate ["      %s.0 : py.Value = py.strLit(\"k\")", "      %n.3 : py.Value = py.intLit(3)",
    attrLine "%x.0" "tag" 0, "      %t.0 : py.Value = py.mkTuple", "      %k.0 : py.Value = py.mkKwargs(%s.0, %n.3)",
    "      %v.1 : py.Value = py.call(%a.0, %t.0, %k.0) ^err.0()"]),
  -- The method's `__func__` and `__self__`, which stop with a gap, as on every method object; its
  -- type.
  ("func", "\n".intercalate [attrLine "%x.0" "describe_regions" 0, attrLine "%a.0" "__func__" 1,
    callLines "%a.1" ["%y.0"] 0, "      %v.1 : py.Value = py.is(%v.0, %y.0)"]),
  ("selfAttr", "\n".intercalate [attrLine "%x.0" "describe_regions" 0, attrLine "%a.0" "__self__" 1,
    "      %v.1 : py.Value = py.is(%a.1, %x.0)"]),
  ("methodType", "\n".intercalate [attrLine "%x.0" "describe_regions" 0, builtinLine "type" 0,
    callLines "%b.0" ["%a.0"] 1]),
  ("methodBool", "\n".intercalate [attrLine "%x.0" "describe_regions" 0,
    "      %b.0 : base.Bool = py.truthy(%a.0) ^err.0()", "      %v.1 : py.Value = py.boolLit(%b.0)"]),
  -- Two reads of a method are two method objects, which `is` doesn't compare.
  ("twoReads", "\n".intercalate [attrLine "%x.0" "describe_regions" 0, attrLine "%x.0" "describe_regions" 1,
    "      %v.1 : py.Value = py.is(%a.0, %a.1)"]),
  -- `==` and `!=` of two methods compare their instances and their functions by identity, as
  -- CPython's `method_richcompare` does: two reads of one method on one instance are equal, and on
  -- two instances not. Two declared methods may be one function under two names or two functions,
  -- which the set doesn't say, so `==` of them on one instance stops, with one adapter or two; so
  -- does `hash`.
  ("eqSame", "\n".intercalate [attrLine "%x.0" "original" 0, attrLine "%x.0" "original" 1,
    "      %v.1 : py.Value = py.eq(%a.0, %a.1) ^err.0()"]),
  ("neSame", "\n".intercalate [attrLine "%x.0" "original" 0, attrLine "%x.0" "original" 1,
    "      %v.1 : py.Value = py.notEq(%a.0, %a.1) ^err.0()"]),
  ("eqOther", "\n".intercalate [attrLine "%x.0" "original" 0, attrLine "%y.0" "original" 1,
    "      %v.1 : py.Value = py.eq(%a.0, %a.1) ^err.0()"]),
  ("eqAlias", "\n".intercalate [attrLine "%x.0" "original" 0, attrLine "%x.0" "alias" 1,
    "      %v.1 : py.Value = py.eq(%a.0, %a.1) ^err.0()"]),
  ("neAlias", "\n".intercalate [attrLine "%x.0" "original" 0, attrLine "%x.0" "alias" 1,
    "      %v.1 : py.Value = py.notEq(%a.0, %a.1) ^err.0()"]),
  ("eqTwin", "\n".intercalate [attrLine "%x.0" "original" 0, attrLine "%x.0" "twin" 1,
    "      %v.1 : py.Value = py.eq(%a.0, %a.1) ^err.0()"]),
  -- On two instances, two methods are not equal, whatever their functions.
  ("eqOtherAlias", "\n".intercalate [attrLine "%x.0" "original" 0, attrLine "%y.0" "alias" 1,
    "      %v.1 : py.Value = py.eq(%a.0, %a.1) ^err.0()"]),
  -- A search and a list's `==` compare their members so.
  ("inAlias", "\n".intercalate [attrLine "%x.0" "original" 0, attrLine "%x.0" "alias" 1,
    "      %l.0 : py.Value = py.mkList(%a.1)", "      %v.1 : py.Value = py.in(%a.0, %l.0) ^err.0()"]),
  ("listAlias", "\n".intercalate [attrLine "%x.0" "original" 0, attrLine "%x.0" "alias" 1,
    "      %l.0 : py.Value = py.mkList(%a.0)", "      %l.1 : py.Value = py.mkList(%a.1)",
    "      %v.1 : py.Value = py.eq(%l.0, %l.1) ^err.0()"]),
  ("inSame", "\n".intercalate [attrLine "%x.0" "original" 0, attrLine "%x.0" "original" 1,
    "      %l.0 : py.Value = py.mkList(%a.1)", "      %v.1 : py.Value = py.in(%a.0, %l.0) ^err.0()"]),
  -- A declared method against a method whose function's `==` runs code, in both orders, and two
  -- reads of one declared method (`mixedFns`).
  ("mixedEq", mixedLines 0), ("mixedNe", mixedLines 1), ("mixedSame", mixedLines 2),
  ("hashMethod", "\n".intercalate [attrLine "%x.0" "original" 0, builtinLine "hash" 0,
    callLines "%b.0" ["%a.0"] 0, "      %v.1 : py.Value = py.noneLit"]),
  -- The instance is itself, and not another.
  ("identity", "\n".intercalate ["      %i.0 : py.Value = py.is(%x.0, %x.0)", "      %i.1 : py.Value = py.is(%x.0, %y.0)",
    "      %v.1 : py.Value = py.mkTuple(%i.0, %i.1)"]),
  -- Every other look stops: an undeclared attribute, `__class__`, `type`, truth, `==`, `hash`, a
  -- write, and an attribute of the class.
  ("undeclared", attrLine "%x.0" "describe_instances" 0 ++ "\n      %v.1 : py.Value = py.noneLit"),
  ("dunderClass", attrLine "%x.0" "__class__" 0 ++ "\n      %v.1 : py.Value = py.noneLit"),
  ("type", "\n".intercalate [builtinLine "type" 0, callLines "%b.0" ["%x.0"] 0, "      %v.1 : py.Value = py.noneLit"]),
  ("truth", "      %b.0 : base.Bool = py.truthy(%x.0) ^err.0()\n      %v.1 : py.Value = py.boolLit(%b.0)"),
  ("eq", "      %v.1 : py.Value = py.eq(%x.0, %y.0) ^err.0()"),
  ("hash", "\n".intercalate [builtinLine "hash" 0, callLines "%b.0" ["%x.0"] 0, "      %v.1 : py.Value = py.noneLit"]),
  ("write", "      %n.7 : py.Value = py.intLit(7)\n      %u.0 : base.Unit = py.setAttr(%x.0, \"describe_regions\", %n.7) ^err.0()\n      %v.1 : py.Value = py.noneLit"),
  ("classAttr", attrLine "%c.0" "describe_regions" 0 ++ "\n      %v.1 : py.Value = py.noneLit"),
  -- A read of the declared method, which an entry of the instance's own `__dict__` would shadow.
  ("read", "      %v.1 : py.Value = py.attr(%x.0, \"describe_regions\") ^err.0()"),
  -- The trace renders no instance, also inside a list.
  ("render", "      %v.1 : py.Value = py.mkList(%x.0)")]

/-- A module with the adapters of `methodModels` and the probes. -/
def methodProg : String :=
  s!"module m \{\n{methodAdapters}{mixedFns}{String.join (methodProbes.map fun (n, b) => methodFn n b)}\
    }"

/-- The entry of the `str` key `k`. -/
def strKey (k : String) : DictEntry := ⟨strHash (.ofString k), .ofString k, .builtin⟩

/-- The start's world `w` with two instances of `EC2`, the first with a `__dict__` of the entries
`dict` if there are any, and the class: the probes' arguments. -/
def methodArgs (dict : Array (DictEntry × Value)) (w : World Run) : World Run × Array Value :=
  match w.modules.models.classRow? "botocore.client" "EC2" with
  | none => (w, #[])
  | some ec2 =>
    let (st, back) := if dict.isEmpty then (w.store, none) else
      let t := dict.foldl (init := DictTable.empty) fun t (e, v) => t.insertNew e v
      let (st, d) := w.store.alloc ⟨.builtin .dict, none, #[], .dict t⟩
      (st, some d)
    let (st, x) := st.alloc ⟨.obj ec2.cls, back, #[], .plain⟩
    let (st, y) := st.alloc ⟨.obj ec2.cls, none, #[], .plain⟩
    ({ w with store := st }, #[.obj x, .obj y, .obj ec2.cls])

/-- The outcome of the probe `f` of `methodProg`, from the start's world for `methodModels` with
the instances of `methodArgs dict`. -/
def runMethod (f : String) (dict : Array (DictEntry × Value) := #[]) : IO String := do
  match ← Module.read Py.env methodProg "t.dyn" with
  | .error e => return s!"read: {e}"
  | .ok m =>
    let entry : Name := .str (.str .base "m") f
    match hp : prepare PySem.model m entry with
    | .error e => return s!"fault: {repr e}"
    | .ok ⟨_, hw, i⟩ =>
      match startRun m (link_of_prepare hp) hw methodModels entry 1000 with
      | .error line => return line
      | .ok snap =>
        let (w, args) := methodArgs dict snap.world
        let o : Outcome PySem.model := runPrepared hw i (args.map fun v => PySem.model.arg v Run)
          100000 (fun _ => 0) { snap with world := w }
        match o.result with
        | .fault f => return faultLine f
        | .ok _ => match o.read? (Except Value Value) with
          | some (.ok v) => return renderOr (render o.snapshot.world v)
          | some (.error e) => return (excTypeLine o.snapshot.world.store e).getD "raised"
          | none => return "no result"

/-- info: self: True
saved: (True, True)
args: (3, True, 1, 2)
kwargs: {'k': 3}
func: --- gap the attribute method.__func__ is not modelled yet
selfAttr: --- gap the attribute method.__self__ is not modelled yet
methodType: <class 'method'>
methodBool: True
twoReads: --- gap is on two equal immediates depends on CPython's caching
eqSame: True
neSame: False
eqOther: False
eqAlias: --- gap whether the model attributes botocore.client.EC2.original and botocore.client.EC2.alias are one object is not modelled
neAlias: --- gap whether the model attributes botocore.client.EC2.original and botocore.client.EC2.alias are one object is not modelled
eqTwin: --- gap whether the model attributes botocore.client.EC2.original and botocore.client.EC2.twin are one object is not modelled
eqOtherAlias: False
inAlias: --- gap whether the model attributes botocore.client.EC2.alias and botocore.client.EC2.original are one object is not modelled
listAlias: --- gap whether the model attributes botocore.client.EC2.original and botocore.client.EC2.alias are one object is not modelled
inSame: True
mixedEq: --- gap == of a method of a run's class and a method of another function, whose == may run code, is not modelled
mixedNe: --- gap == of a method of a run's class and a method of another function, whose == may run code, is not modelled
mixedSame: True
hashMethod: --- gap the hash of this value is not modelled yet
identity: (True, False)
undeclared: --- gap a look at an instance of the model's class botocore.client.EC2, other than a read of a method it declares, is not modelled
dunderClass: --- gap a look at an instance of the model's class botocore.client.EC2, other than a read of a method it declares, is not modelled
type: --- gap a look at an instance of the model's class botocore.client.EC2, other than a read of a method it declares, is not modelled
truth: --- gap a look at an instance of the model's class botocore.client.EC2, other than a read of a method it declares, is not modelled
eq: --- gap a look at an instance of the model's class botocore.client.EC2, other than a read of a method it declares, is not modelled
hash: --- gap a look at an instance of the model's class botocore.client.EC2, other than a read of a method it declares, is not modelled
write: --- gap a look at an instance of the model's class botocore.client.EC2, other than a read of a method it declares, is not modelled
classAttr: --- gap a look at the model's class botocore.client.EC2 is not modelled
read: <method object>
render: --- gap the trace does not render an instance of the model's class botocore.client.EC2 -/
#guard_msgs in
#eval do for (f, _) in methodProbes do IO.println s!"{f}: {← runMethod f}"

-- With `describe_regions` in the first instance's `__dict__`, the read gives that entry.
/-- info: 7 -/
#guard_msgs in
#eval do IO.println (← runMethod "read" #[(strKey "describe_regions", .int 7)])

-- With a `symHash` key in that `__dict__`, which may equal `"read"`, the read stops.
/-- info: --- gap the __dict__ of an instance of the model's class botocore.client.EC2, whose keys may run code, is not modelled -/
#guard_msgs in
#eval do
  let key : DictEntry := ⟨.symbolic (.addr 3), .symHash (.addr 3), .symHash⟩
  IO.println (← runMethod "read" #[(key, .int 7)])

end StrataPython.Dyn.Sem.ModelStartClassesTest
