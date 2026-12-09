/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataPython.Dyn.Sem.Table
import StrataDyn.DDMRead
import StrataPython.Dyn.Sem.Run
import StrataPython.Dyn.Translate
import StrataPythonTest.Util.DynRun
-- The `#guard`s and `#eval`s below run as compiled code.
meta import StrataPython.Dyn.Sem.Table
meta import StrataDyn.DDMRead
meta import StrataPython.Dyn.Sem.Run
meta import StrataPython.Dyn.Translate
meta import StrataPythonTest.Util.DynRun

set_option autoImplicit false

/-!
# The import of a model module

The check of a run's model modules, the hooks of the run's model table, the start that binds each
attribute to its adapter, and small modules in the IR's text, run with the model modules `models`.
Each module holds the adapters' functions it names, as functions of the adapters' module
(`ModelModules.adapters`); each adapter returns its arguments.
-/

namespace StrataPython.Dyn.Sem.ModelImportsTest

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn StrataPython.Dyn.Sem

/-- The attribute `n`, whose adapter is the function `ad_<n>` of the adapters' module. -/
def attr (n : String) : ModelAttr := ⟨n, s!"ad_{n}"⟩

/-- `boto3` with `client`, the package `botocore` with no attribute, and `botocore.client` with
`Config`. -/
def models : RunModels :=
  { modules := #[("boto3", #[attr "client"]), ("botocore", #[]), ("botocore.client", #[attr "Config"])] }

/-! ## The check -/

#guard models.check matches .ok ()

/-- The message of the check's refusal of `rm`, if it refuses it. -/
def refusal (rm : RunModels) : Option String :=
  match rm.check with
  | .error msg => some msg
  | .ok () => none

-- Sorted, with no name twice: modules and each module's attributes.
#guard refusal { models with modules := models.modules.reverse } ==
  some "the model modules are not sorted by name, or a module is listed twice"
#guard refusal { models with modules := #[("boto3", #[])] ++ models.modules } ==
  some "the model modules are not sorted by name, or a module is listed twice"
#guard refusal { models with modules := #[("boto3", #[attr "client", attr "client"])] } ==
  some "the attributes of the model module boto3 are not sorted by name, or one is listed twice"
#guard refusal { models with modules := #[("boto3", #[attr "resource", attr "client"])] } ==
  some "the attributes of the model module boto3 are not sorted by name, or one is listed twice"
-- Closed under parent packages.
#guard refusal { models with modules := #[("botocore.client", #[])] } ==
  some "the model module botocore.client has no model module for its package botocore"
-- No attribute named as a submodule of the set, which the submodule's import sets on its package.
#guard refusal { models with modules := #[("botocore", #[attr "client"]), ("botocore.client", #[])] } ==
  some "the attribute botocore.client is a model module, which its import sets on botocore"
-- A module name is a dotted name, with no empty part, that Core's strings hold.
#guard refusal { models with modules := #[("a..b", #[])] } ==
  some "the model module name 'a..b' is not a dotted name"
#guard refusal { models with modules := #[("boto3" ++ String.singleton (Char.ofNat 0x30000), #[])] } ==
  some s!"the model module name 'boto3{String.singleton (Char.ofNat 0x30000)}' is not a string Core holds"
-- No fixed module and not the adapters' module; no dotted or dunder attribute, no name that Core's
-- strings don't hold.
#guard refusal { models with modules := #[("typing", #[])] } ==
  some "the model module typing is one the semantics fixes"
#guard refusal { models with modules := #[(ModelModules.adapters, #[])] } ==
  some "the model module <model adapters> is the adapters' module"
#guard refusal { models with modules := #[("boto3", #[attr "a.b"])] } ==
  some "the attribute name 'a.b' of the model module boto3 is not a name"
#guard refusal { models with modules := #[("boto3", #[attr "__name__"])] } ==
  some "the attribute boto3.__name__ is a dunder, which no adapter gives"
#guard refusal { models with modules := #[("boto3", #[attr (String.singleton (Char.ofNat 0x30000))])] } ==
  some s!"the attribute name '{String.singleton (Char.ofNat 0x30000)}' of the model module boto3 is not a string Core holds"
-- Every name is one line, so that a gap or a refusal that names it stays one line of the trace: no
-- module, attribute or adapter name holds a control character or a line separator.
#guard refusal { models with modules := #[("boto3", #[⟨"a\nsecond line", "ad_client"⟩])] } ==
  some "the attribute name \"a\\nsecond line\" of the model module boto3 holds a control character or a line separator"
#guard refusal { models with modules := #[("sdk\n", #[])] } ==
  some "the model module name \"sdk\\n\" holds a control character or a line separator"
#guard refusal { models with modules := #[("boto3", #[⟨"client", "ad\tclient"⟩])] } ==
  some "the adapter name \"ad\\tclient\" of the attribute boto3.client holds a control character or a line separator"
-- The refusal escapes what `String.quote` leaves raw, a C1 control and a line separator, so that
-- it stays one line too.
#guard refusal { models with modules := #[("boto3", #[⟨"a" ++ String.singleton (Char.ofNat 0x2028) ++ "b", "ad_client"⟩])] } ==
  some "the attribute name \"a\\u2028b\" of the model module boto3 holds a control character or a line separator"
#guard refusal { models with modules := #[("sdk" ++ String.singleton (Char.ofNat 0x85), #[])] } ==
  some "the model module name \"sdk\\x85\" holds a control character or a line separator"
#guard ModelModules.lineSafe ("a\nb" ++ String.singleton (Char.ofNat 0x85) ++ String.singleton (Char.ofNat 0x2029)) ==
  "a\\x0ab\\x85\\u2029"
-- A name of one line that is no identifier stays, as Python reads it with `getattr`.
#guard refusal { models with modules := #[("boto3", #[⟨"a second line", "ad_client"⟩])] } == none

/-! ## The hooks -/

/-- Whether `impls` fills the import hook of `module`. -/
def hooks (impls : Impls) (module : String) : Bool := (impls.method .module (importHook module)).isSome

/-- The model table of `models`, as far as the hooks read it: its modules. -/
def table : ModelTable := { modules := models.modules.map (·.1) }

/-- Module names to try: the fixed ones, the set's, the adapters' module, and others. -/
def names : List String :=
  ModelModules.fixed ++ models.modules.toList.map (·.1) ++
    [ModelModules.adapters, "sys", "os", "types", "collections", "abc", "re", "boto", "botocore.x", "m", ""]

-- Every model module has a hook.
#guard models.modules.all fun (module, _) => hooks (Modules.modelImports table.modules) module
-- The fixed modules are `builtins`, which the initial module table holds, and the modules whose
-- import a piece models, so that `RunModels.check` refuses exactly the modules a model would not
-- reach.
#guard ((w0 : World Run).modules.map["builtins"]?).isSome
#guard names.filter (hooks Assembly.impls) == ModelModules.fixed.erase "builtins"
-- The run's table fills the hooks of exactly the fixed modules and the set: none for the
-- adapters' module.
#guard names.all fun module => hooks (Assembly.implsWith table) module ==
  ((ModelModules.fixed.erase "builtins").contains module || models.modules.any (·.1 == module))
-- With no model module, it fills those of the fixed modules.
#guard names.all fun module => hooks (Assembly.implsWith {}) module == hooks Assembly.impls module
-- An import hook is the one callee whose call reads the model modules.
#guard (Value.bound .none .module (importHook "boto3") .method).isImportHook
#guard !(Value.bound .none .module "__repr__" .method).isImportHook

/-! ## Runs -/

/-- A function object by its name and module, a module by its name, an exception by its class and
arguments, `none` for any other object. -/
def showObj : Obj Run → Option String
  | { payload := .func f, .. } => some s!"function {f.name} of {DynRun.showV f.module}"
  | { payload := .module mo, .. } => some s!"module {mo.name}"
  | { cls, payload := .exc e, .. } => some s!"exception {DynRun.showV cls}{DynRun.showV e.args}"
  | _ => none

/-- The function `f` of the module `module` that returns its arguments, with Python's calling
convention. -/
def echo (module f : String) : String :=
  s!"  func @|{module}.{f}|(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) \{
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%args.0)
      ret(%r.0)
  }
"

/-- The function `f` of the adapters' module that returns the string `s`, with Python's calling
convention. -/
def constFn (f s : String) : String :=
  s!"  func @|{ModelModules.adapters}.{f}|(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) \{
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %s.0 : py.Value = py.strLit(\"{s}\")
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%s.0)
      ret(%r.0)
  }
"

/-- The function `name` with no parameters that runs `b` and returns `b`'s value `%v.0`, or the
exception it raises, as a module's body does. -/
def bodyFn (name b : String) : String := s!"  func {name}() -> base.Except(py.Value, py.Value) \{
    entry.0():
{b}
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%v.0)
      ret(%r.0)
    err.0(%e.0 : py.Value):
      %r.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%e.0)
      ret(%r.1)
  }
"

/-- Lines `k` of a body of the adapters' module that bind its global `g` to a function object of its
function `code`, as the translation of `def` does. -/
def bindLines (g code : String) (k : Nat) : String :=
  s!"      %ac.{k} : py.Value = py.mkClosure[[]](@|{ModelModules.adapters}.{code}|, \"{g}\", \"{ModelModules.adapters}\")
      %agd.{k} : py.Value = py.moduleDict(\"{ModelModules.adapters}\")
      %ags.{k} : py.Value = py.strLit(\"{g}\")
      %au.{k} : base.Unit = py.setItem(%agd.{k}, %ags.{k}, %ac.{k}) ^err.0()
"

/-- The body of the adapters' module that binds each global of `binds` to its function, then
returns the built-in `len`. -/
def adaptersBodyFn (binds : List (String × String)) : String :=
  bodyFn "@|<model adapters>.<module>|" (String.join (binds.zipIdx.map fun ((g, code), k) =>
    bindLines g code k) ++ "      %v.0 : py.Value = py.loadGlobal(\"<model adapters>\", \"len\") ^err.0()")

/-- A module with the adapters `adapters` and the functions `extra`, whose `@m.main` runs `body`
and returns `body`'s value `%v.0`, or the exception it raises. -/
def prog (adapters : List String) (body : String) (extra : String := "") : String :=
  s!"module m \{
{String.join (adapters.map (echo ModelModules.adapters))}{extra}  func @m.main() -> py.Value \{
    entry.0():
{body}
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

/-- A body that reads the built-in `len`, which a body that may raise needs. -/
def noop : String := "      %v.0 : py.Value = py.loadGlobal(\"m\", \"len\") ^err.0()"

/-- Run `@m.main` of `text` with the model modules `rm`. -/
def run (text : String) (rm : RunModels := models) : IO Unit := DynRun.runMain showObj text (models := rm)

/-- The adapters of `models`. -/
def adapters : List String := ["ad_client", "ad_Config"]

/-- `import boto3; boto3.client("s3")`. -/
def callClient : String := "      %m.0 : py.Value = py.importModule(\"boto3\") ^err.0()
      %c.0 : py.Value = py.attr(%m.0, \"client\") ^err.0()
      %s.0 : py.Value = py.strLit(\"s3\")
      %x.0 : py.Value = py.mkTuple(%s.0)
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%c.0, %x.0, %k.0) ^err.0()"

-- `import boto3; boto3.client("s3")` calls the adapter.
/-- info: ('s3',) -/
#guard_msgs in
#eval run (prog adapters callClient)

-- The attribute is the model attribute, the same at each read, and `from boto3 import client`
-- reads it.
/-- info: <model attribute boto3.client> -/
#guard_msgs in
#eval run (prog adapters "      %v.0 : py.Value = py.importFrom(\"boto3\", \"client\") ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (prog adapters "      %c.0 : py.Value = py.importFrom(\"boto3\", \"client\") ^err.0()
      %m.0 : py.Value = py.importModule(\"boto3\") ^err.0()
      %d.0 : py.Value = py.attr(%m.0, \"client\") ^err.0()
      %v.0 : py.Value = py.is(%c.0, %d.0)")

-- Two attributes may name one SDK object, as `boto3.Session` and `boto3.session.Session` do: `is`
-- on two different ones stops with a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap
  "whether the model attributes boto3.client and botocore.client.Config are one object is not modelled" -/
#guard_msgs in
#eval run (prog adapters "      %c.0 : py.Value = py.importFrom(\"boto3\", \"client\") ^err.0()
      %d.0 : py.Value = py.importFrom(\"botocore.client\", \"Config\") ^err.0()
      %v.0 : py.Value = py.is(%c.0, %d.0)")

-- An attribute may be any SDK object, `None` or the class of what its adapter returns included:
-- `is` against any other value stops with the attribute's gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a use of the model attribute boto3.client other than a call is not modelled" -/
#guard_msgs in
#eval run (prog adapters "      %c.0 : py.Value = py.importFrom(\"boto3\", \"client\") ^err.0()
      %n.0 : py.Value = py.noneLit
      %v.0 : py.Value = py.is(%n.0, %c.0)")

-- Any use that inspects the attribute stops with its gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a use of the model attribute boto3.client other than a call is not modelled" -/
#guard_msgs in
#eval run (prog adapters "      %c.0 : py.Value = py.importFrom(\"boto3\", \"client\") ^err.0()
      %v.0 : py.Value = py.attr(%c.0, \"__name__\") ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "a use of the model attribute boto3.client other than a call is not modelled" -/
#guard_msgs in
#eval run (prog adapters "      %c.0 : py.Value = py.importFrom(\"boto3\", \"client\") ^err.0()
      %b.0 : base.Bool = py.truthy(%c.0) ^err.0()
      %v.0 : py.Value = py.noneLit")

-- The module has its `__name__`, and a second import gives the same module.
/-- info: 'boto3' -/
#guard_msgs in
#eval run (prog adapters "      %m.0 : py.Value = py.importModule(\"boto3\") ^err.0()
      %v.0 : py.Value = py.attr(%m.0, \"__name__\") ^err.0()")

/-- info: True -/
#guard_msgs in
#eval run (prog adapters "      %m.0 : py.Value = py.importModule(\"boto3\") ^err.0()
      %n.0 : py.Value = py.importModule(\"boto3\") ^err.0()
      %v.0 : py.Value = py.is(%m.0, %n.0)")

-- `import botocore.client` imports the package first; the package's `client` is then the
-- submodule, and the submodule's `Config` calls its adapter.
/-- info: True -/
#guard_msgs in
#eval run (prog adapters "      %a.0 : py.Value = py.importModule(\"botocore.client\") ^err.0()
      %b.0 : py.Value = py.importModule(\"botocore\") ^err.0()
      %c.0 : py.Value = py.attr(%b.0, \"client\") ^err.0()
      %v.0 : py.Value = py.is(%c.0, %a.0)")

/-- info: ('s3',) -/
#guard_msgs in
#eval run (prog adapters "      %a.0 : py.Value = py.importModule(\"botocore.client\") ^err.0()
      %b.0 : py.Value = py.importModule(\"botocore\") ^err.0()
      %c.0 : py.Value = py.attr(%b.0, \"client\") ^err.0()
      %d.0 : py.Value = py.attr(%c.0, \"Config\") ^err.0()
      %s.0 : py.Value = py.strLit(\"s3\")
      %x.0 : py.Value = py.mkTuple(%s.0)
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%d.0, %x.0, %k.0) ^err.0()")

-- Before the submodule's import, the package has no such attribute: a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute botocore.client is not modelled yet" -/
#guard_msgs in
#eval run (prog adapters "      %b.0 : py.Value = py.importModule(\"botocore\") ^err.0()
      %v.0 : py.Value = py.attr(%b.0, \"client\") ^err.0()")

-- A name the program never reads stops with a gap, not `AttributeError`.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute boto3.resource is not modelled yet" -/
#guard_msgs in
#eval run (prog adapters "      %m.0 : py.Value = py.importModule(\"boto3\") ^err.0()
      %v.0 : py.Value = py.attr(%m.0, \"resource\") ^err.0()")

/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute boto3.resource is not modelled yet" -/
#guard_msgs in
#eval run (prog adapters "      %v.0 : py.Value = py.importFrom(\"boto3\", \"resource\") ^err.0()")

-- A write to any attribute stops with a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "an attribute write to the module boto3 is not modelled yet" -/
#guard_msgs in
#eval run (prog adapters "      %m.0 : py.Value = py.importModule(\"boto3\") ^err.0()
      %n.0 : py.Value = py.noneLit
      %u.0 : base.Unit = py.setAttr(%m.0, \"client\", %n.0) ^err.0()
      %v.0 : py.Value = py.noneLit")

-- The start binds an attribute to the function of the adapters' module, and to no other: a
-- function of that name in another module is no adapter, and a write to the adapters' module's
-- global of that name changes nothing.
/-- info: --- refused model modules: the adapter ad_client is no function of the adapters' module -/
#guard_msgs in
#eval run (prog ["ad_Config"] noop (echo "m" "ad_client"))

/-- info: ('s3',) -/
#guard_msgs in
#eval run (prog adapters "      %n.0 : py.Value = py.noneLit
      %gd.0 : py.Value = py.moduleDict(\"<model adapters>\")
      %gs.0 : py.Value = py.strLit(\"ad_client\")
      %u.0 : base.Unit = py.setItem(%gd.0, %gs.0, %n.0) ^err.0()
      %m.0 : py.Value = py.importModule(\"boto3\") ^err.0()
      %c.0 : py.Value = py.attr(%m.0, \"client\") ^err.0()
      %s.0 : py.Value = py.strLit(\"s3\")
      %x.0 : py.Value = py.mkTuple(%s.0)
      %k.0 : py.Value = py.mkKwargs
      %v.0 : py.Value = py.call(%c.0, %x.0, %k.0) ^err.0()")

-- The adapters' module has no import hook: even the IR's import of its name stops with a gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "import of module <model adapters> is not modelled yet" -/
#guard_msgs in
#eval run (prog adapters "      %v.0 : py.Value = py.importModule(\"<model adapters>\") ^err.0()")

-- An adapter takes Python's calling convention, as the function of a `def` without defaults does.
/-- info: --- refused model modules: the adapter ad_client does not take Python's calling convention -/
#guard_msgs in
#eval run (prog ["ad_Config"] noop "  func @|<model adapters>.ad_client|() -> py.Value {
    entry.0():
      %n.0 : py.Value = py.noneLit
      ret(%n.0)
  }
")

-- The function of a `def` with a default, such as `def ad_client(name, region=None)`, takes its
-- defaults first, then `args` and `kwargs`, so it is no adapter either, and its refusal says why.
/-- info: --- refused model modules: the adapter ad_client has a default, which an adapter can't have yet -/
#guard_msgs in
#eval run (prog ["ad_Config"] noop "  func @|<model adapters>.ad_client|(%defaults.0 : py.Value, %kwdefaults.0 : py.Value, %args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%defaults.0 : py.Value, %kwdefaults.0 : py.Value, %args.0 : py.Value, %kwargs.0 : py.Value):
      %n.0 : py.Value = py.noneLit
      %r.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%n.0)
      ret(%r.0)
  }
")

-- After the adapters' module's body, each adapter's name is bound to its function of that name, so
-- a call of the attribute runs what the module binds.
/-- info: ('s3',) -/
#guard_msgs in
#eval run (prog adapters callClient
  (adaptersBodyFn [("ad_client", "ad_client"), ("ad_Config", "ad_Config")]))

-- A second `def` of an adapter's name is the function `ad_client.1`, which the body binds: the
-- start refuses the name rather than call the first.
/-- info: --- refused model modules: the adapter ad_client names more than one function of the adapters' module -/
#guard_msgs in
#eval run (prog adapters callClient (constFn "ad_client.1" "second" ++
  adaptersBodyFn [("ad_client", "ad_client.1"), ("ad_Config", "ad_Config")]))

-- A body that binds the name to another function, as `ad_client = other` or a decorator does, or
-- leaves it unbound.
/-- info: --- refused model modules: after its body, the adapters' module doesn't bind ad_client to its function ad_client -/
#guard_msgs in
#eval run (prog adapters callClient (constFn "other" "other" ++
  adaptersBodyFn [("ad_client", "other"), ("ad_Config", "ad_Config")]))

/-- info: --- refused model modules: after its body, the adapters' module doesn't bind ad_client to its function ad_client -/
#guard_msgs in
#eval run (prog adapters callClient (adaptersBodyFn [("ad_Config", "ad_Config")]))

-- A body that binds both adapters, then writes a key that is not an exact `str` to the module's
-- dict, or leaves an adapter's name `undef`.
/-- info: --- refused model modules: after its body, the adapters' module's dict holds or has held a key that is not an exact str -/
#guard_msgs in
#eval run (prog adapters callClient (bodyFn "@|<model adapters>.<module>|"
  (bindLines "ad_client" "ad_client" 0 ++ bindLines "ad_Config" "ad_Config" 1 ++
    "      %kd.0 : py.Value = py.moduleDict(\"<model adapters>\")
      %ki.0 : py.Value = py.intLit(7)
      %ku.0 : base.Unit = py.setItem(%kd.0, %ki.0, %ki.0) ^err.0()
      %v.0 : py.Value = py.noneLit")))

/-- info: --- refused model modules: after its body, the adapters' module doesn't bind ad_client to its function ad_client -/
#guard_msgs in
#eval run (prog adapters callClient (bodyFn "@|<model adapters>.<module>|"
  (bindLines "ad_client" "ad_client" 0 ++ bindLines "ad_Config" "ad_Config" 1 ++
    "      %kd.0 : py.Value = py.moduleDict(\"<model adapters>\")
      %ks.0 : py.Value = py.strLit(\"ad_client\")
      %kv.0 : py.Value = py.undef(\"ad_client\")
      %ku.0 : base.Unit = py.setItem(%kd.0, %ks.0, %kv.0) ^err.0()
      %v.0 : py.Value = py.noneLit")))

-- The start refuses model modules that the check refuses.
/-- info: --- refused model modules: the model modules are not sorted by name, or a module is listed twice -/
#guard_msgs in
#eval run (prog adapters noop) { modules := models.modules.reverse }

-- Without the model modules, the import stops with a gap, as before, and the adapters' functions
-- are plain functions that the start doesn't look at.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "import of module boto3 is not modelled yet" -/
#guard_msgs in
#eval run (prog adapters "      %v.0 : py.Value = py.importModule(\"boto3\") ^err.0()") {}

/-- info: len -/
#guard_msgs in
#eval run (prog [] noop "  func @|<model adapters>.ad_client|() -> py.Value {
    entry.0():
      %n.0 : py.Value = py.noneLit
      ret(%n.0)
  }
") {}

/-- A body that reads `typing.TYPE_CHECKING`. -/
def typingBody : String := "      %m.0 : py.Value = py.importModule(\"typing\") ^err.0()
      %v.0 : py.Value = py.attr(%m.0, \"TYPE_CHECKING\") ^err.0()"

-- With no model module, a built-in's test for a `None` key views the key as before: a marker as
-- `min`'s key stops with its gap.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "a pyhard marker used as a value is not modelled" -/
#guard_msgs in
#eval run (prog [] "      %f.0 : py.Value = py.loadGlobal(\"m\", \"min\") ^err.0()
      %l.0 : py.Value = py.mkList()
      %kn.0 : py.Value = py.strLit(\"key\")
      %dn.0 : py.Value = py.strLit(\"default\")
      %n.0 : py.Value = py.intLit(7)
      %k.0 : py.Value = py.importFrom(\"pyhard\", \"OLD\") ^err.0()
      %x.0 : py.Value = py.mkTuple(%l.0)
      %kw.0 : py.Value = py.mkKwargs(%kn.0, %k.0, %dn.0, %n.0)
      %v.0 : py.Value = py.call(%f.0, %x.0, %kw.0) ^err.0()") {}

-- A model module never shadows a fixed one: the start refuses `typing`, and even a model table
-- that held it leaves `typing` the model of the library's, whose `TYPE_CHECKING` a model module
-- would not have.
/-- info: --- refused model modules: the model module typing is one the semantics fixes -/
#guard_msgs in
#eval run (prog [] typingBody) { modules := #[("typing", #[])] }

/-- info: False -/
#guard_msgs in
#eval show IO Unit from do
  match ← Module.read Py.env (prog [] typingBody) "t.dyn" with
  | .error e => IO.println s!"read: {e}"
  | .ok m => match prepare PySem.model m (.str (.str .base "m") "main") with
    | .error f => IO.println s!"fault: {repr f}"
    | .ok ⟨_, hw, i⟩ =>
      let w : World Run :=
        { (w0 : World Run) with modules := { (w0 : World Run).modules with models := ⟨#["typing"], #[], #[]⟩ } }
      let o : Outcome PySem.model := runPrepared hw i #[] 1000 (fun _ => 0) ⟨{}, w⟩
      IO.println ((o.read? Value).map DynRun.showV |>.getD "no value")

-- A module of the table below a made package is its attribute only when an import made it: with
-- no model module, a translated module `dataclasses.demo`, which `py.moduleDict` adds to the table,
-- leaves `dataclasses.demo` a gap; without it, `AttributeError`, as CPython.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute dataclasses.demo is not modelled yet" -/
#guard_msgs in
#eval run (prog [] "      %g.0 : py.Value = py.moduleDict(\"dataclasses.demo\")
      %m.0 : py.Value = py.importModule(\"dataclasses\") ^err.0()
      %v.0 : py.Value = py.attr(%m.0, \"demo\") ^err.0()") {}

/-- info: exception AttributeError("module 'dataclasses' has no attribute 'demo'",) -/
#guard_msgs in
#eval run (prog [] "      %m.0 : py.Value = py.importModule(\"dataclasses\") ^err.0()
      %v.0 : py.Value = py.attr(%m.0, \"demo\") ^err.0()") {}

-- The same with model modules: a translated `botocore.exceptions` is no attribute of `botocore`.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute botocore.exceptions is not modelled yet" -/
#guard_msgs in
#eval run (prog adapters "      %g.0 : py.Value = py.moduleDict(\"botocore.exceptions\")
      %b.0 : py.Value = py.importModule(\"botocore\") ^err.0()
      %v.0 : py.Value = py.attr(%b.0, \"exceptions\") ^err.0()")

-- An import sets an immediate child only: `getattr(a, "b.c")` is no grandchild.
/-- info: fault: Strata.Dyn.Exec.Fault.gap "the attribute a.b.c is not modelled yet" -/
#guard_msgs in
#eval run (prog [] "      %c.0 : py.Value = py.importModule(\"a.b.c\") ^err.0()
      %a.0 : py.Value = py.importModule(\"a\") ^err.0()
      %v.0 : py.Value = py.attr(%a.0, \"b.c\") ^err.0()")
  { modules := #[("a", #[]), ("a.b", #[]), ("a.b.c", #[])] }

/-! ## The start binds each attribute to its adapter

A checked instance of `modelStart_binds`, with two attributes of two modules, and a world that
binds them to each other's adapter, which `startBinds` rejects. -/

/-- The prepared module `text` and the world that the start makes for it with `rm`, or why there is
none. -/
def started (text : String) (rm : RunModels := models) :
    IO (Except String ((_ : LModule PySem.model.at) × World Run)) := do
  match ← Module.read Py.env text "t.dyn" with
  | .error e => return .error s!"read: {e}"
  | .ok m => match prepare PySem.model m (.str (.str .base "m") "main") with
    | .error f => return .error s!"fault: {repr f}"
    | .ok ⟨lm, _, _⟩ => return (modelStart lm rm).map (⟨lm, ·⟩)

/-- `w` with its model table's two attributes bound to each other's adapter. -/
def swapped (w : World Run) : World Run :=
  let t := w.modules.models
  let attrs := match t.attrs.toList with
    | [(m, n, .model m' n' a), (k, l, .model k' l' b)] => #[(m, n, .model m' n' b), (k, l, .model k' l' a)]
    | _ => t.attrs
  { w with modules := { w.modules with models := { t with attrs } } }

/-- info: binds: true; swapped: false; attributes: [(boto3, client), (botocore.client, Config)] -/
#guard_msgs in
#eval show IO Unit from do
  match ← started (prog adapters noop) with
  | .error e => IO.println e
  | .ok ⟨lm, w⟩ =>
    let ix := adapterIndex lm
    IO.println s!"binds: {startBinds ix models w}; swapped: {startBinds ix models (swapped w)}; \
      attributes: {w.modules.models.attrs.toList.map fun (m, n, _) => s!"({m}, {n})"}"

-- The start's world adds the adapters' function objects to the initial world and nothing else:
-- its module table is the initial one, which holds no name of the adapters' module.
/-- info: true -/
#guard_msgs in
#eval show IO Unit from do
  match ← started (prog adapters noop) with
  | .error e => IO.println e
  | .ok ⟨_, w⟩ => IO.println (w.modules.map.toList.map (·.1) == (w0 : World Run).modules.map.toList.map (·.1))

/-! ## Traces -/

/-- A module with the adapters `adapters` and the adapters' module's body `adaptersBody`, if any,
whose `@m.body` runs `body`, which returns `None`. -/
def bodyProg (adapters : List String) (adaptersBody : Option String) (body : String) : String :=
  s!"module m \{
{String.join (adapters.map (echo ModelModules.adapters))}{(adaptersBody.map (bodyFn "@|<model adapters>.<module>|")).getD ""}{bodyFn "@m.body" body}}"

/-- Lines that print `s` with the module `module`'s `print`, with `%v.0` the result `None`. -/
def printLines (module s : String) : String :=
  s!"      %p.0 : py.Value = py.loadGlobal(\"{module}\", \"print\") ^err.0()
      %s.0 : py.Value = py.strLit(\"{s}\")
      %x.0 : py.Value = py.mkTuple(%s.0)
      %k.0 : py.Value = py.mkKwargs
      %c.0 : py.Value = py.call(%p.0, %x.0, %k.0) ^err.0()
      %v.0 : py.Value = py.noneLit"

/-- The trace of `@m.body` of `text`, run with the model modules `rm`. -/
def trace (text : String) (rm : RunModels := models) : IO Unit := do
  match ← Module.read Py.env text "t.dyn" with
  | .error e => IO.println s!"read: {e}"
  | .ok m => IO.print (runModuleThen m (.str (.str .base "m") "body") "m" [] { models := rm })

-- The trace shows the program's globals.
/-- info: --- stdout 0

--- outcome
ok
--- globals
boto3 = <module object>
-/
#guard_msgs in
#eval trace (bodyProg adapters none "      %m.0 : py.Value = py.importModule(\"boto3\") ^err.0()
      %gd.0 : py.Value = py.moduleDict(\"m\")
      %gs.0 : py.Value = py.strLit(\"boto3\")
      %u.0 : base.Unit = py.setItem(%gd.0, %gs.0, %m.0) ^err.0()
      %v.0 : py.Value = py.noneLit")

-- The trace can't print a global that holds a model attribute as CPython's prints the SDK's
-- object, so the globals section ends with a gap of its own, after the outcome.
/-- info: --- stdout 0

--- outcome
ok
--- globals
--- gap the trace does not render the model attribute boto3.client
-/
#guard_msgs in
#eval trace (bodyProg adapters none "      %c.0 : py.Value = py.importFrom(\"boto3\", \"client\") ^err.0()
      %gd.0 : py.Value = py.moduleDict(\"m\")
      %gs.0 : py.Value = py.strLit(\"client\")
      %u.0 : base.Unit = py.setItem(%gd.0, %gs.0, %c.0) ^err.0()
      %v.0 : py.Value = py.noneLit")

/-- A body of the adapters' module that binds its adapters and its global `region`, and prints
`adapters`. -/
def adaptersSetup : String :=
  bindLines "ad_client" "ad_client" 0 ++ bindLines "ad_Config" "ad_Config" 1 ++
  "      %rg.0 : py.Value = py.strLit(\"eu-west-1\")
      %rcd.0 : py.Value = py.moduleDict(\"<model adapters>\")
      %rcs.0 : py.Value = py.strLit(\"region\")
      %ru.0 : base.Unit = py.setItem(%rcd.0, %rcs.0, %rg.0) ^err.0()
" ++ printLines ModelModules.adapters "adapters"

-- The adapters' module's body runs before the program, but what it prints is no output of the
-- program: the SDK counts as imported before the program starts.
/-- info: --- stdout 8
program

--- outcome
ok
--- globals
-/
#guard_msgs in
#eval trace (bodyProg adapters (some adaptersSetup) (printLines "m" "program"))

-- After the adapters' module's body, which binds its global, the module table holds the
-- adapters' module under its name, which no `import` names, beside `builtins`.
/-- info: [<model adapters>, builtins] -/
#guard_msgs in
#eval show IO Unit from do
  match ← Module.read Py.env (bodyProg adapters (some adaptersSetup) noop) "t.dyn" with
  | .error e => IO.println s!"read: {e}"
  | .ok m => match hp : prepare PySem.model m (.str (.str .base "m") "body") with
    | .error f => IO.println s!"fault: {repr f}"
    | .ok ⟨_, hw, _⟩ => match startRun m (link_of_prepare hp) hw models (.str (.str .base "m") "body") 1000 with
      | .error line => IO.println line
      | .ok snap => IO.println (snap.world.modules.map.toList.map (·.1))

-- Every function of the adapters' module is in it, a numbered second `def` and a nested function
-- included; no function of another module is.
#guard ModelModules.inAdapters (ModelModules.adapterCode "f")
#guard ModelModules.inAdapters (.num (ModelModules.adapterCode "f") 1)
#guard ModelModules.inAdapters (.str (ModelModules.adapterCode "f") "g")
#guard ModelModules.inAdapters ModelModules.adaptersBody
#guard !ModelModules.inAdapters (.str (.str .base "m") "main")
#guard !ModelModules.inAdapters (.str (.str (.str .base "m") "f") "<model adapters>")

-- A run refuses a program entry of the adapters' module, whose body the start runs; the same
-- module runs from `@m.body` (above).
/-- info: --- refused model modules: the program's entry <model adapters>.<module> is a function of the adapters' module
-/
#guard_msgs in
#eval show IO Unit from do
  match ← Module.read Py.env (bodyProg adapters (some adaptersSetup) noop) "t.dyn" with
  | .error e => IO.println s!"read: {e}"
  | .ok m => IO.print (runModuleThen m ModelModules.adaptersBody ModelModules.adapters [] { models })

-- A model module is no module of the program and no package above one, whose names the program's
-- own would be: the start refuses the set before the adapters' body runs, which here imports the
-- program's module `m` as the model module.
/-- info: --- refused model modules: the model module m is the program's module m, or a package above it
-/
#guard_msgs in
#eval trace (bodyProg adapters (some (bindLines "ad_client" "ad_client" 0 ++
    "      %v.0 : py.Value = py.importModule(\"m\") ^err.0()")) (printLines "m" "program"))
  { modules := #[("m", #[attr "client"])] }

-- A model module whose name only begins with the program's module's is no such module: the same
-- start, whose body imports it, runs the program.
/-- info: --- stdout 8
program

--- outcome
ok
--- globals
-/
#guard_msgs in
#eval trace (bodyProg adapters (some (bindLines "ad_client" "ad_client" 0 ++
    "      %v.0 : py.Value = py.importModule(\"mm\") ^err.0()")) (printLines "m" "program"))
  { modules := #[("mm", #[attr "client"])] }

-- The inlining stage and the comprehension-effects check see only the program, which reaches its
-- own module only by `import __main__`. So the start refuses an adapters' module that names
-- `__main__`, a module below it or a module of the program, in an import, a reference to a member,
-- a namespace dict or a global load, in its body or in any other of its functions, and one that
-- names a module by anything but a constant, or holds a code pointer to a function outside the
-- adapters' module, which it could run.
/-- Lines `line` of the adapters' module's body, after it binds its adapters. -/
def adaptersWith (line : String) : String :=
  bindLines "ad_client" "ad_client" 0 ++ bindLines "ad_Config" "ad_Config" 1 ++ line

/-- info: --- refused model modules: the function <model adapters>.<module> of the adapters' module names __main__, a module of the program or a module that no constant gives, or holds a code pointer to a function outside the adapters' module
-/
#guard_msgs in
#eval trace (bodyProg adapters (some (adaptersWith
    "      %v.0 : py.Value = py.importModule(\"__main__\") ^err.0()")) (printLines "m" "program"))

/-- info: --- refused model modules: the function <model adapters>.<module> of the adapters' module names __main__, a module of the program or a module that no constant gives, or holds a code pointer to a function outside the adapters' module
-/
#guard_msgs in
#eval trace (bodyProg adapters (some (adaptersWith
    "      %v.0 : py.Value = py.importFrom(\"__main__\", \"helper\") ^err.0()")) (printLines "m" "program"))

/-- info: --- refused model modules: the function <model adapters>.<module> of the adapters' module names __main__, a module of the program or a module that no constant gives, or holds a code pointer to a function outside the adapters' module
-/
#guard_msgs in
#eval trace (bodyProg adapters (some (adaptersWith
    "      %v.0 : py.Value = py.loadGlobal(\"__main__.sub\", \"x\") ^err.0()")) (printLines "m" "program"))

/-- info: --- refused model modules: the function <model adapters>.<module> of the adapters' module names __main__, a module of the program or a module that no constant gives, or holds a code pointer to a function outside the adapters' module
-/
#guard_msgs in
#eval trace (bodyProg adapters (some (adaptersWith
    "      %v.0 : py.Value = py.moduleDict(\"m\")")) (printLines "m" "program"))

/-- info: --- refused model modules: the function <model adapters>.<module> of the adapters' module names __main__, a module of the program or a module that no constant gives, or holds a code pointer to a function outside the adapters' module
-/
#guard_msgs in
#eval trace (bodyProg adapters (some (adaptersWith
    "      %v.0 : py.Value = py.qualifiedRef(\"m\", \"helper\") ^err.0()")) (printLines "m" "program"))

/-- info: --- refused model modules: the function <model adapters>.<module> of the adapters' module names __main__, a module of the program or a module that no constant gives, or holds a code pointer to a function outside the adapters' module
-/
#guard_msgs in
#eval trace (bodyProg adapters (some (adaptersWith
    "      %s.9 : base.String = const \"boto3\"
      %c.9 : base.Ref(base.String) = base.refNew[base.String](%s.9)
      %q.9 : base.String = base.refGet[base.String](%c.9)
      %v.0 : py.Value = py.importModule(%q.9) ^err.0()")) (printLines "m" "program"))

/-- info: --- refused model modules: the function <model adapters>.<module> of the adapters' module names __main__, a module of the program or a module that no constant gives, or holds a code pointer to a function outside the adapters' module
-/
#guard_msgs in
#eval trace (bodyProg adapters (some (adaptersWith
    "      %r.9 : base.Except(py.Value, py.Value) = base.callCode[[], base.Except(py.Value, py.Value)](@m.body)
      %v.0 : py.Value = py.noneLit")) (printLines "m" "program"))

/-- info: --- refused model modules: the function <model adapters>.<module> of the adapters' module names __main__, a module of the program or a module that no constant gives, or holds a code pointer to a function outside the adapters' module
-/
#guard_msgs in
#eval trace ((bodyProg adapters (some (adaptersWith
    "      %u.9 : base.Unit = base.callCode[[], base.Unit](@|aux.touch|)
      %v.0 : py.Value = py.noneLit")) (printLines "m" "program")).replace "module m {" "module m {
  func @|aux.touch|() -> base.Unit {
    entry.0():
      %d.0 : py.Value = py.moduleDict(\"m\")
      %u.0 : base.Unit = base.unit
      ret(%u.0)
  }")

-- An instruction inside a region counts too.
/-- info: --- refused model modules: the function <model adapters>.<module> of the adapters' module names __main__, a module of the program or a module that no constant gives, or holds a code pointer to a function outside the adapters' module
-/
#guard_msgs in
#eval trace (bodyProg adapters (some (adaptersWith
    "      %xs.9 : py.Value = py.mkList()
      %v.0 : py.Value = py.listComp(%xs.9) ^err.0() {
        each.0(%out.0 : py.ListAcc, %item.0 : py.Value):
          %append.0 : base.Unit = py.compAppend(%out.0) ^propagate.1() {
            elt.0():
              %mm.0 : py.Value = py.importModule(\"__main__\") ^propagate.2()
              %ok.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%mm.0)
              ret(%ok.0)
            propagate.2(%exc.4 : py.Value):
              %exc.5 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.4)
              ret(%exc.5)
          }
          %unit.0 : base.Unit = base.unit
          %ok.1 : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%unit.0)
          ret(%ok.1)
        propagate.1(%exc.0 : py.Value):
          %exc.1 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%exc.0)
          ret(%exc.1)
      }")) (printLines "m" "program"))

-- A function of the adapters' module other than its body, such as a nested function, counts too.
/-- info: --- refused model modules: the function <model adapters>.ad_client.inner of the adapters' module names __main__, a module of the program or a module that no constant gives, or holds a code pointer to a function outside the adapters' module -/
#guard_msgs in
#eval run (prog adapters noop (bodyFn "@|<model adapters>.ad_client.inner|"
    "      %v.0 : py.Value = py.importModule(\"__main__\") ^err.0()"))

-- An adapters' module that names a model module and its own module, and holds code pointers to its
-- own functions, starts.
/-- info: --- stdout 8
program

--- outcome
ok
--- globals
-/
#guard_msgs in
#eval trace (bodyProg adapters (some (adaptersWith
    "      %b.9 : py.Value = py.importModule(\"boto3\") ^err.0()
      %v.0 : py.Value = py.loadGlobal(\"<model adapters>\", \"len\") ^err.0()")) (printLines "m" "program"))

#guard ModelModules.collides "m" "m"
#guard ModelModules.collides "a" "a.m"
#guard !ModelModules.collides "a.m" "a"
#guard !ModelModules.collides "m" "mm"
#guard !ModelModules.collides "m" "m_"

-- The start checks the set before it names a module, so that its refusal stays one line: here the
-- model module is the program's module `a\nb`, a name that the check refuses first.
/-- info: --- refused model modules: the model module name "a\nb" holds a control character or a line separator
-/
#guard_msgs in
#eval IO.print (runModuleThen (PyTranslate.translate "a\nb" #[]).module
  (.str (.str .base "a\nb") "<module>") "a\nb" [] { models := { modules := #[("a\nb", #[])] } })

-- Without model modules, the adapters' body doesn't run.
/-- info: --- stdout 8
program

--- outcome
ok
--- globals
-/
#guard_msgs in
#eval trace (bodyProg adapters (some adaptersSetup) (printLines "m" "program")) {}

-- A run whose adapters' body raises or stops runs nothing of the program.
/-- info: --- refused model modules: the body of the adapters' module raised
-/
#guard_msgs in
#eval trace (bodyProg adapters (some "      %n.0 : py.Value = py.loadGlobal(\"<model adapters>\", \"nope\") ^err.0()
      %v.0 : py.Value = py.noneLit") (printLines "m" "program"))

-- A run refuses model modules that the check refuses, and runs nothing.
/-- info: --- refused model modules: the model modules are not sorted by name, or a module is listed twice
-/
#guard_msgs in
#eval trace (bodyProg adapters none (printLines "m" "program"))
  { modules := #[("boto3", #[]), ("boto3", #[attr "client"])] }

end StrataPython.Dyn.Sem.ModelImportsTest
