/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Name
public import Strata.DL.Util.SmtStr

set_option autoImplicit false

/-!
# The model modules of a run

A source program imports an SDK's module, such as `boto3`, only as a model module: a run's start
gives the Python semantics the set of model modules, and each module's attributes are the names
the program reads from it, each with its adapter, a function of the adapters' module
(`ModelModules.adapters`), which a program can neither import nor name the globals of. The run's
start (`StrataPython/Dyn/Sem/Run.lean`) checks the set
(`RunModels.check`), makes each adapter's function object, and gives the module's import hook
(`StrataPython/Dyn/Sem/Modules/ModelImports.lean`) the table of their values.

The set is plain data, sorted, so that a proof can evaluate it in the kernel: the modules by
name, and each module's attributes by name. `RunModels.check` refuses a set that the semantics
can't take. What no check can see, since the semantics never runs the SDK, is the set's writer's
duty (`RunModels`): the semantics agrees with CPython only on a set that meets it.
-/

namespace StrataPython.Dyn

open Strata.Dyn (Name)

@[expose] public section

/-- An attribute of a model module: the name the program reads from the module, and the name of its
adapter, a function of the adapters' module, which a call of the attribute calls. -/
structure ModelAttr where
  name : String
  adapter : String
  deriving Repr, DecidableEq

/-- The model modules of a run, each with its attributes: the modules sorted by name, and each
module's attributes sorted by name. -/
abbrev ModelModules := Array (String × Array ModelAttr)

/-- **The adapters' module**: the Python module whose functions are the adapters of the model
modules' attributes, translated with this name. It is no identifier, nor a dotted name of them, so
no `import` statement names it. A program can still spell it as a string, as CPython's
`__import__` and `importlib.import_module` take one; the semantics' every other way to a module by
its name (`__import__`, `importlib`, `sys.modules`) stops with a gap, and a rule that adds one must
not give this module, nor its globals, to a program. -/
def ModelModules.adapters : String := "<model adapters>"

/-- The code of the adapter `f`: the function `f` of the adapters' module, as the translator names
it. -/
def ModelModules.adapterCode (f : String) : Name := .str (.str .base adapters) f

/-- The body of the adapters' module, which a run with model modules runs before the program. -/
def ModelModules.adaptersBody : Name := adapterCode "<module>"

/-- The module of the function `f`: the first segment of its name, as in the names that the
translator gives a module's functions, its body's, a second `def`'s (`f.1`) and a nested
function's (`f.g`). -/
def ModelModules.moduleOf : Name → Option String
  | .base => none
  | .str .base m => some m
  | .str n _ | .num n _ => moduleOf n

/-- Whether `f` names a function of the adapters' module, which no program's entry may be. -/
def ModelModules.inAdapters (f : Name) : Bool := moduleOf f == some adapters

/-- Whether the model module `m` would shadow the program's module `p`: it is that module, or a
package above it. -/
def ModelModules.collides (m p : String) : Bool := p == m || p.startsWith (m ++ ".")

/-- The attributes of the model modules `ms`, each with its module, in order. -/
def ModelModules.flat (ms : ModelModules) : List (String × ModelAttr) :=
  ms.toList.flatMap fun (m, as) => as.toList.map (m, ·)

/-- **A class of a model module**, such as an SDK's client class, which the run's start makes: its
name, its base, by its module and name, which the check takes only as `object` (`none`), and its
methods: the names the program reads from its instances, sorted, each with its adapter. -/
structure RunModelClass where
  name : String
  base : Option (String × String) := none
  methods : Array ModelAttr := #[]
  deriving Repr, DecidableEq

/-- The classes of a run's model modules, by module: the modules sorted by name, and each module's
classes sorted by name. -/
abbrev ModelClasses := Array (String × Array RunModelClass)

/-- The classes `cs`, each with its module, in order. -/
def ModelClasses.flat (cs : ModelClasses) : List (String × RunModelClass) :=
  cs.toList.flatMap fun (m, xs) => xs.toList.map (m, ·)

/-- The methods that the classes `cs` declare, each with its module and class, in order. -/
def ModelClasses.methods (cs : ModelClasses) : List (String × String × ModelAttr) :=
  (ModelClasses.flat cs).flatMap fun (m, c) => c.methods.toList.map (m, c.name, ·)

/-- **The model modules of a run**: the set, sorted (`RunModels.check`), and the classes of its
modules.

The semantics never runs the SDK, so it can't check the duties of whoever writes a set, which say
when its reading of an import is what CPython does with the real SDK (`docs/PythonToDyn.md`, its
list of assumptions); the programs of `StrataPythonTest/Dyn/model_premises/` pin what it answers
for a set that breaks one. Whoever writes a set lists
* an attribute only if the SDK module binds the name to one callable object for the whole run,
  from before the program starts, and reading the name has no effect (no module `__getattr__`
  that makes a new object or prints, say); and only with an adapter whose call does what a call of
  that object does, without showing the adapters' module. The semantics reads each attribute from
  the run's model table, one value for the run, with no step, and `is` answers yes for two reads
  of one attribute. In boto3, `DEFAULT_SESSION` is no such name: the first `boto3.client` call
  rebinds it, from `None` to a session. And `boto3.client` makes a new class at each call, so its
  adapter breaks the duty if it makes instances of one class, of which `type(a) is type(b)` is
  true for two clients;
* a class only if the SDK's objects that the models give as its instances are of exactly that
  class, which the SDK makes once for the run; and a method only if it is a plain function of the
  class, whose read on an instance has no effect and gives the function bound to the instance,
  with an adapter that does what a call of the function does, the instance its first argument. A
  fresh instance that an SDK call gives has no entry of its own `__dict__` for a method that its
  class declares, which a read of the method would give instead (no-shadow);
* a module only under its own `__name__`, as a module of the exact type `module` that no other name
  of the set names: the semantics makes one module of that type for each name, with the name as
  its `__name__`. `os.path`, whose module is `posixpath`, is no such name;
* a dotted module `a.b` only if the package `a` binds `b` to it for the whole run: the semantics
  reads the package's attribute as the submodule. CPython's import sets it when it first imports
  `a.b`, before the program starts, and sets nothing at a later import, so a package whose body
  then rebinds `b` keeps its own value;
* only modules whose import, before the program starts, leaves everything that the program can
  observe as the body of the adapters' module leaves it, or, with no body, as the run's start
  makes it: the semantics runs that body in its place. An SDK whose import sets a built-in breaks
  this.

And one duty of the classes together, apart from the one class each key names: where a run's
model modules list SDK classes, two listed class keys do not denote one SDK class object (no key
re-exports another's class). -/
structure RunModels where
  modules : ModelModules := #[]
  classes : ModelClasses := #[]
  deriving Repr, DecidableEq

/-- **Every adapter of the run**, in the order of the function objects that the start makes: each
model attribute's (`ModelModules.flat`), then each declared method's (`ModelClasses.methods`). -/
def RunModels.adapters (rm : RunModels) : List String :=
  (ModelModules.flat rm.modules).map (·.2.adapter) ++
    (ModelClasses.methods rm.classes).map (·.2.2.adapter)

instance : Inhabited RunModels := ⟨{}⟩

/-- The modules whose import a part of the built-in library models, or that the module table
holds from the start, which no model module may shadow. -/
def ModelModules.fixed : List String := ["builtins", "typing", "dataclasses", "pyhard"]

/-- Whether `s` is a string that Core's strings hold. -/
def ModelModules.heldString (s : String) : Bool := (Strata.SmtStr.ofString? s).isSome

/-- Whether the names `ns` are strictly increasing: sorted, with no name twice. -/
def ModelModules.strictlySorted (ns : List String) : Bool :=
  (ns.zip (ns.drop 1)).all fun (a, b) => decide (a < b)

/-- Whether the character `c` keeps a line one line: it is no control character (C0, DEL or C1)
and no line or paragraph separator. -/
def ModelModules.lineChar (c : Char) : Bool :=
  !(c.toNat < 0x20 || (0x7f ≤ c.toNat && c.toNat < 0xa0) || c.toNat == 0x2028 || c.toNat == 0x2029)

/-- Whether the name `s` is one line (`lineChar`), so that a line of the trace that names it, a
gap's or a refusal's, stays one line. -/
def ModelModules.oneLine (s : String) : Bool := s.all lineChar

/-- The text `s` for a diagnostic: each character that breaks a line (`lineChar`) written as its
escape, `\x0a` or `\u2028`, so that the line that names it stays one line. -/
def ModelModules.lineSafe (s : String) : String :=
  s.foldl (fun acc c => if lineChar c then acc.push c else acc ++ escape c.toNat) ""
where
  escape (n : Nat) : String :=
    let h := String.ofList (Nat.toDigits 16 n)
    let (pre, width) := if n < 0x100 then ("\\x", 2) else ("\\u", 4)
    pre ++ "".pushn '0' (width - h.length) ++ h

/-- The name `s` quoted for a diagnostic: `String.quote`, which escapes C0 and DEL but leaves the
C1 controls and the line separators as they are, then `lineSafe`. -/
def ModelModules.quoteLine (s : String) : String := lineSafe s.quote

/-- Whether `s` is an ASCII identifier: an ASCII letter or `_`, then ASCII letters, digits and `_`.
It is a subset of Python's identifiers, which also take other letters (`π`, `café`). -/
def ModelModules.isIdent (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || c == '_'
  | [] => false

/-- Whether `s` is a dunder, such as `__name__`. -/
def ModelModules.isDunder (s : String) : Bool := s.startsWith "__" && s.endsWith "__"

/-- **The check of a run's model modules**, which a caller runs before it gives the set to the
semantics: the modules and each module's attributes are sorted with no name twice; the set holds
each module's parent packages; no module is the adapters' module or one of the fixed modules; every
name, an adapter's too, is one line (`ModelModules.oneLine`); every module name is a dotted name
of ASCII identifiers (`isIdent`), and every module and attribute name a string Core's strings hold;
and an attribute name has no dot, is not a dunder, which the module answers itself (`__name__`) or
stops with a gap on, and is no name of a submodule of the set, which its import sets on the package.
The classes' modules are model modules, sorted with no module twice, and each module's classes
sorted with no name twice; a class's name is an ASCII identifier and no dunder, and no attribute or
submodule name of its module, so that a dotted name names one thing; its base is `object`; and
its methods are sorted ASCII identifiers with no name twice, none a dunder, each adapter's name one
line. The start also refuses a set that holds a module of the program (`Sem.programModule?`), after
this check, so that no refusal names a module that is not one line, and a class whose module is or
is below a module of the library's classes (`modelStart`). -/
def RunModels.check (rm : RunModels) : Except String Unit := do
  let names := rm.modules.toList.map (·.1)
  let notOneLine := "holds a control character or a line separator"
  unless ModelModules.strictlySorted names do
    throw "the model modules are not sorted by name, or a module is listed twice"
  for (m, attrs) in rm.modules do
    unless ModelModules.oneLine m do
      throw s!"the model module name {ModelModules.quoteLine m} {notOneLine}"
    let parts := m.splitOn "."
    if parts.any (·.isEmpty) then throw s!"the model module name '{m}' is not a dotted name"
    unless ModelModules.heldString m do throw s!"the model module name '{m}' is not a string Core holds"
    if m == ModelModules.adapters then throw s!"the model module {m} is the adapters' module"
    if ModelModules.fixed.contains m then throw s!"the model module {m} is one the semantics fixes"
    unless parts.all ModelModules.isIdent do
      throw s!"the model module name '{m}' is not an ASCII dotted name of identifiers"
    for i in List.range (parts.length - 1) do
      let p := ".".intercalate (parts.take (i + 1))
      unless names.contains p do throw s!"the model module {m} has no model module for its package {p}"
    unless ModelModules.strictlySorted (attrs.toList.map (·.name)) do
      throw s!"the attributes of the model module {m} are not sorted by name, or one is listed twice"
    for a in attrs do
      unless ModelModules.oneLine a.name do
        throw s!"the attribute name {ModelModules.quoteLine a.name} of the model module {m} \
          {notOneLine}"
      unless ModelModules.oneLine a.adapter do
        throw s!"the adapter name {ModelModules.quoteLine a.adapter} of the attribute {m}.{a.name} \
          {notOneLine}"
      if a.name.isEmpty || a.name.contains '.' then
        throw s!"the attribute name '{a.name}' of the model module {m} is not a name"
      if ModelModules.isDunder a.name then
        throw s!"the attribute {m}.{a.name} is a dunder, which no adapter gives"
      if names.contains s!"{m}.{a.name}" then
        throw s!"the attribute {m}.{a.name} is a model module, which its import sets on {m}"
      unless ModelModules.heldString a.name do
        throw s!"the attribute name '{a.name}' of the model module {m} is not a string Core holds"
  unless ModelModules.strictlySorted (rm.classes.toList.map (·.1)) do
    throw "the classes' modules are not sorted by name, or a module is listed twice"
  for (m, cs) in rm.classes do
    let some (_, attrs) := rm.modules.find? (·.1 == m) |
      throw s!"the classes of {ModelModules.lineSafe m} belong to no model module"
    unless ModelModules.strictlySorted (cs.toList.map (·.name)) do
      throw s!"the classes of the model module {m} are not sorted by name, or one is listed twice"
    for c in cs do
      unless ModelModules.isIdent c.name do
        throw s!"the class '{ModelModules.lineSafe c.name}' of the model module {m} is not an \
          ASCII identifier"
      if ModelModules.isDunder c.name then
        throw s!"the class {m}.{c.name} is a dunder, which names no model class"
      if attrs.any (·.name == c.name) then
        throw s!"the class {m}.{c.name} is also an attribute of {m}"
      if names.contains s!"{m}.{c.name}" then
        throw s!"the class {m}.{c.name} is a model module"
      if let some (bm, bc) := c.base then
        throw s!"the base {ModelModules.lineSafe bm}.{ModelModules.lineSafe bc} of the class \
          {m}.{c.name} is not object, the only base a class of the run takes"
      unless ModelModules.strictlySorted (c.methods.toList.map (·.name)) do
        throw s!"the methods of the class {m}.{c.name} are not sorted by name, or one is listed twice"
      for a in c.methods do
        unless ModelModules.isIdent a.name do
          throw s!"the method name '{ModelModules.lineSafe a.name}' of the class \
            {m}.{c.name} is not an ASCII identifier"
        if ModelModules.isDunder a.name then
          throw s!"the method {m}.{c.name}.{a.name} is a dunder, which no adapter gives"
        unless ModelModules.oneLine a.adapter do
          throw s!"the adapter name {ModelModules.quoteLine a.adapter} of the method \
            {m}.{c.name}.{a.name} {notOneLine}"

end

end StrataPython.Dyn
