/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Classes
public import StrataPython.Admission.Names
public import StrataPython.Admission.ModelTable
public import StrataPython.Admission.Restrictions

/-! # The admission pass: the rules for PySpec models

A PySpec model stands for a library, so a program must not depend on what the model doesn't
define (docs/PythonToDyn.md §11, "The admission rule for PySpec models"). The pass rejects a
program that:
- reads from a model class a name that the model doesn't define, e.g. `C.extra`
  (`model-names`);
- uses a model class other than as a callee, the base of an attribute read, an annotation, an
  `except` type, a class `isinstance` or `issubclass` tests against, or a class base, e.g.
  `k = C` or `f(C)`: the pass could no longer see `k.extra` (`model-names`);
- subscripts a model class, e.g. `C[int]` (`model-names`);
- uses a model module other than as the base of an attribute read, e.g. `[k]` after `k = lib`
  (`module-value`);
- writes an attribute of a model class (`rigid-shapes`; the shape rules reject a delete);
- applies, to a fresh instance of a model class, an operation that CPython performs through a
  special method that the model doesn't define as CPython looks it up, e.g. `len(C())` when no
  model class of `C`'s MRO defines `__len__` before a standard-library class
  (`model-special-methods`). A class whose model MRO declares `__new__` may give an instance of
  another class, so this rule doesn't decide the operations on `C()` then.

A program class whose base is a model class is rejected (`computed-base`), so the MRO of a model
instance holds only model and standard-library classes. Every other operation on a model
instance, e.g. on a variable that holds one, `{**C()}` or `range(C())`, is the analysis-based rule
`model-special-methods`, which no analysis checks yet.

A name that some binding, in any scope, ties to a model module or class is resolved only when
every binding agrees; otherwise the name is rejected (`model-names`), so that no model class
escapes the rules under another name.

The rules rely on one invariant: no program module is a model module, or a package of one. The
`rebinding` rule keeps it: a program module that hides a module that the pass models is
rejected. So a module name means one module, and the rules can keep program modules and model
modules in containers keyed by name alone, e.g. `ProgramInfo.modules` and the table's modules:
`bindingMeaning` looks a module up among the program modules first, and among the models
otherwise.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange)
open StrataPython (stmt expr cmpop operator unaryop opt_expr withitem comprehension excepthandler keyword)
open Model

public section

/-- A model function or method, by its module, the path of its class in the module (empty for a
module function) and its name. A joined string would not do: the method `f` of class `C` of
module `lib` and the function `f` of module `lib.C` are both `lib.C.f`. -/
structure FuncKey where
  module : String
  path : Array String
  name : String
  deriving BEq, Hashable, Repr, Inhabited

instance : ToString FuncKey where
  toString k := ".".intercalate ([k.module] ++ k.path.toList ++ [k.name])

/-- The PySpec model set that the program is checked against. -/
structure Models where
  table : Table := {}
  info : AdmissionInfo := {}
  /-- The declarations of the model classes, by module and path. -/
  decls : Std.HashMap (String × Array String) Specs.ClassDef := {}
  /-- Why each model class and type alias is open for the stub rule (`modelOpenness`). -/
  openness : Std.HashMap String (Option String) := {}
  /-- The declarations of each model function and method: its overloads, or else its one
  declaration. -/
  funcs : Std.HashMap FuncKey (Array Specs.FunctionDecl) := {}
  deriving Inhabited

/-- A function's or method's declarations: its overloads, or else the others. -/
def callableDecls (ds : Array Specs.FunctionDecl) : Array Specs.FunctionDecl :=
  let ovs := ds.filter (·.isOverload)
  if ovs.isEmpty then ds else ovs

/-- The models of the table `t`. -/
def Models.ofTable (t : Table) : Models :=
  let functions := t.modules.foldl (fun h (m, es) => es.foldl (fun h (n, e) => match e with
    | .func ovs base => h.insert { module := m, path := #[], name := n } (callableDecls (ovs ++ base.toArray))
    | _ => h) h) {}
  -- Each class's methods, grouped by name in one pass.
  let funcs := t.classes.foldl (fun h c =>
    let byName : Std.HashMap String (Array Specs.FunctionDecl) := c.decl.methods.foldl
      (fun m f => m.alter f.name (·.getD #[] |>.push f)) {}
    byName.fold (fun h n ds =>
      h.insert { module := c.module, path := c.path, name := n } (callableDecls ds)) h) functions
  { table := t, info := admissionInfo t
    decls := t.classes.foldl (fun h c => h.insert (c.module, c.path) c.decl) {}
    openness := modelOpenness t, funcs }

/-- Whether `(module, path)` is a model class. -/
def Models.isClass (ms : Models) (module : String) (path : Array String) : Bool :=
  ms.info.classes.contains (module, path)

/-- `e` as an attribute chain: its root name and its attributes, in order. -/
def attrChain : expr SourceRange → Option (String × List String)
  | .Name _ n _ => some (n.val, [])
  | .Attribute _ v a _ => (attrChain v).map fun (r, as) => (r, as ++ [a.val])
  | _ => none

/-- What a name or an attribute chain stands for, as the PySpec models see it. -/
inductive ModelRef where
  /-- A model module, or a package on the way to one. -/
  | module (name : String)
  /-- A model class, by its module and its path in it. -/
  | cls (module : String) (path : Array String)
  /-- A type alias of a model module, which the model's body doesn't bind. -/
  | alias
  /-- A model function, or a method of the class that defines it. -/
  | func (key : FuncKey)
  /-- Something else that a model module or class gives. -/
  | other
  /-- A name that some binding ties to the models, but the pass can't tell what it stands for. -/
  | ambiguous
  /-- A member that the table doesn't declare and that the by-design rules deny
  (`memberByDesign`), or a name that the models import from one, e.g. a member of `sys` that
  `check` drops: the name rules reject every use of it, so this rule says nothing. -/
  | denied
  deriving Inhabited, BEq, Repr

/-- Whether `name` is a model module, or a package on the way to one. -/
def Models.isModuleOrPackage (ms : Models) (name : String) : Bool :=
  ms.table.modules.any fun (m, _) => m == name || m.startsWith (name ++ ".")

/-- What `e`, an entry of the table, stands for, following at most `fuel` imports. A ghost, a
chain of imports longer than `fuel`, and an import whose source the table doesn't declare, e.g.
a name of a module outside the model set, are `.ambiguous`: the models don't give their values.
An import of a member that the table doesn't declare and that the by-design rules deny
(`memberByDesign`) is `.denied`. -/
def Models.entryRefFuel (ms : Models) : Nat → Entry → ModelRef
  | _, .cls c => .cls c.module c.path
  | _, .alias _ => .alias
  | _, .ghost _ => .ambiguous
  | 0, .imported _ => .ambiguous
  | fuel + 1, .imported src =>
    match ms.table.find? (toString src.pythonModule) src.name with
    | some (.func ..) => .func { module := toString src.pythonModule, path := #[], name := src.name }
    | some e => ms.entryRefFuel fuel e
    | none => match ms.table.nestedIndex[toString src]? with
      | some c => .cls c.module c.path
      | none =>
        if (memberByDesign (toString src.pythonModule) src.name).isSome then .denied else .ambiguous
  | _, .func .. => .ambiguous

/-- What `e`, an entry of the table, stands for, following its imports through the table. The
table has no import cycles, so a chain of imports visits each module at most once. -/
def Models.entryRef (ms : Models) (e : Entry) : ModelRef :=
  ms.entryRefFuel (ms.table.modules.size + 1) e

/-- What `a` stands for in the model module (or package) `mod`. When `mod.a` is a model module
too, the attribute depends on the order of the imports, and is `.ambiguous` unless the model of
`mod` doesn't bind `a` and `imported` says that an import has loaded the submodule. For example,
`import p.q` makes `p.q` the submodule, unless `p` binds `q` while it runs, e.g. by
`from .q import q`: then `p.q` stays what `p` bound. A package that is neither a model module
nor a program module may bind `a` itself too, but `unmodelled-member` rejects every read of its
`p.q`, as "not yet", so this rule treats `p.q` as the submodule there, and doesn't reject the read
a second time. A member that the table doesn't declare and that the by-design rules deny
(`memberByDesign`) is `.denied`. -/
def Models.moduleMember (ms : Models) (imported : String → Bool) (mod a : String) : ModelRef :=
  match ms.table.find? mod a, ms.isModuleOrPackage s!"{mod}.{a}" with
  | some _, true => .ambiguous
  | some (.func ..), false => .func { module := mod, path := #[], name := a }
  | some e, false => ms.entryRef e
  | none, true => if imported s!"{mod}.{a}" then .module s!"{mod}.{a}" else .ambiguous
  | none, false => if (memberByDesign mod a).isSome then .denied else .other

/-- What the name `v`, the value of a class variable of the model class `pp` of module `mm`,
stands for. As in CPython's class body, `v` is a nested class, a method or a class variable of
the class itself, or a name of the module. A field of the class is `.ambiguous`, since it may
have a value in the class body. A name of both is `.ambiguous`, because PySpec doesn't
keep the order of the body, and so is a name of neither, e.g. a builtin such as `len`. A type
alias is `.alias`, as when the module's name is read directly, and anything else that isn't a
class or a function, e.g. a ghost, is `.ambiguous`: the models don't give its value. `fuel` bounds a chain of class variables, such as `J = K` and
`K = B`. -/
def Models.classVarRef (ms : Models) (i : ModelClassInfo) (mm : String) (pp : Array String)
    (v : String) : Nat → ModelRef
  | 0 => .ambiguous
  | fuel + 1 =>
    let inClass : Option ModelRef :=
      -- A field of the class may have a value in the class body, which `v` would then read.
      if i.fields.contains v then some .ambiguous
      else if i.nested.contains v then some (.cls mm (pp.push v))
      else if i.methods.contains v then some (.func { module := mm, path := pp, name := v })
      else i.classVars[v]?.map fun w => ms.classVarRef i mm pp w fuel
    let inModule : Option ModelRef := (ms.table.find? mm v).map fun
      | .func .. => .func { module := mm, path := #[], name := v }
      | e => ms.entryRef e
    let r : ModelRef := match inClass, inModule with
      | some _, some _ => .ambiguous
      | some r, none | none, some r => r
      | none, none => .ambiguous
    match r with
    | .cls .. | .func _ | .alias | .ambiguous | .denied => r
    | _ => .ambiguous

/-- What `a` stands for on the model class `c`: the first class of `c`'s MRO whose dict holds
`a` answers, as CPython's lookup does; a field of the class stops the lookup, as `.other`, since
it may have a value in the class body. A nested class, or a class variable bound to a class, is
that class, and a method is a model function. So is the `__init__` that the model table
synthesizes for a class whose model declares none: it is the library's own `__init__`, and as a
function without a declaration it has no contract. A name that the class binds twice
(`boundTwice`) is `.ambiguous`. Anything else is `.other`. -/
def Models.classMember (ms : Models) (c : String × Array String) (a : String) : ModelRef :=
  match ms.info.mroOf (.model c.1 c.2) with
  | none => .other
  | some mro => (mro.toList.findSome? fun
      | .model mm pp => match ms.info.classes[(mm, pp)]? with
        | some i =>
          if i.twice.contains a then some .ambiguous
          -- A field may have a value in the class body, which hides a base's attribute.
          else if i.fields.contains a then some .other
          else if i.nested.contains a then some (.cls mm (pp.push a))
          else match i.classVars[a]? with
            | some v => some (ms.classVarRef i mm pp v (i.classVars.size + 1))
            | none =>
              if i.methods.contains a then some (.func { module := mm, path := pp, name := a })
              else if a == "__init__" && i.ownNames.contains a then
                some (.func { module := mm, path := pp, name := a })
              else none
        | none => some .ambiguous
      | .std _ => some .other).getD .other

/-- The by-design rule for the class variable `a` of the model class `c`, with the member that it
reaches, if the by-design rules deny that member. As `classMember` looks `a` up, the first class
of `c`'s MRO that binds `a` answers. A class variable that names a class variable of its class,
such as `J = K`, is followed, as `classVarRef` follows it. One that names a name `v` of its module
`mm` gets the rule of the member `mm.v` (`memberByDesign`), also through the models' imports
(`denials`, the `modelImportDenials` of the name rules), or, when the module doesn't bind `v`, the
rule of the builtin `v` (`builtinDenied`), e.g. `K = eval`. A dotted name gets the rule of the
member that it spells. -/
def Models.classVarDenial (ms : Models) (denials : Std.HashMap (String × String) (Rule × String))
    (c : String × Array String) (a : String) : Option (Rule × String) :=
  let member (mm v : String) : Option (Rule × String) :=
    match (v.splitOn ".").reverse with
    | name :: rest@(_ :: _) =>
      let path := ".".intercalate rest.reverse
      ((memberByDesign path name).map (·, v)) <|> denials[(path, name)]?
    | _ => ((memberByDesign mm v).map (·, s!"{mm}.{v}")) <|> denials[(mm, v)]? <|>
      if (ms.table.find? mm v).isNone then (builtinDenied v).map (·, s!"the builtin {v}") else none
  let rec value (i : ModelClassInfo) (mm v : String) : Nat → Option (Rule × String)
    | 0 => none
    | fuel + 1 => ((i.classVars[v]?).bind fun w => value i mm w fuel) <|> member mm v
  match ms.info.mroOf (.model c.1 c.2) with
  | none => none
  | some mro => (mro.toList.findSome? fun
      | .model mm pp => match ms.info.classes[(mm, pp)]? with
        | some i =>
          match i.classVars[a]? with
          | some w => some (value i mm w (i.classVars.size + 1))
          | none =>
            if i.fields.contains a || i.nested.contains a || i.methods.contains a then some none
            else none
        | none => some none
      | .std _ => some none).join

/-- The model classes whose instances may read a class variable that the by-design rules deny
(`classVarDenial`), or whose MRO the pass can't compute, each with the rule and the phrase that
says why, e.g. "whose instances may read K, which the PySpec models bind to the builtin eval". A
denied variable is one of a class of the class's MRO, as the class's lookup finds it, or one of a
class nested in a class of its MRO, at any depth, e.g. `I.K` for a nested class `I` with `K = sr`:
an instance reads it as `x.I.K`. The pass doesn't know what an instance of a class without an MRO
reads (`ModelMro.lean`), so such a class gets the rule `model-names`, and so does every class whose
MRO holds a class in which such a class is nested, at any depth. -/
def Models.classDenials (ms : Models) (denials : Std.HashMap (String × String) (Rule × String)) :
    Std.HashMap (String × Array String) (Rule × String) := Id.run do
  -- The classes with a denial of their own, and, for each class nested in a class of an MRO, the
  -- classes of those MROs with the nested class's name. A denial is the rule, the path of what an
  -- instance reads (empty for a class without an MRO) and the member that it reaches (none when
  -- what an instance reaches is a class without an MRO).
  let mut found : Std.HashMap (String × Array String) (Rule × String × Option String) := {}
  let mut work : Array (String × Array String) := #[]
  let mut outer : Std.HashMap (String × Array String) (Array ((String × Array String) × String)) := {}
  for (c, _) in ms.info.classes do
    let some mro := ms.info.mroOf (.model c.1 c.2)
      | found := found.insert c (.modelNames, "", none)
        work := work.push c
    let classes := mro.toList.filterMap fun
      | .model mm pp => some (mm, pp)
      | .std _ => none
    let own := classes.findSome? fun k => (ms.decls[k]?).bind fun d =>
      d.classVars.findSome? fun v =>
        (ms.classVarDenial denials c v.name).map fun (rule, src) => (rule, v.name, some src)
    if let some r := own then
      found := found.insert c r
      work := work.push c
    for k in classes do
      for sub in ((ms.decls[k]?).map (·.subclasses)).getD #[] do
        outer := outer.alter (k.1, k.2.push sub.name) (·.getD #[] |>.push (c, sub.name))
  -- A search back from the classes with a denial of their own: each class enters the worklist
  -- once, when it is first found, so the steps are at most the classes.
  for _ in [0:ms.info.classes.size + 1] do
    let some n := work.back? | break
    work := work.pop
    let some (rule, v, src) := found[n]? | continue
    for (c, name) in outer.getD n #[] do
      if !found.contains c then
        found := found.insert c (rule, if v.isEmpty then name else s!"{name}.{v}", src)
        work := work.push c
  return found.map fun _ (rule, v, src) => (rule, match src, v.isEmpty with
    | some src, _ => s!"whose instances may read {v}, which the PySpec models bind to {src}"
    | none, true => "whose MRO the pass can't compute, so the pass doesn't know what its instances read"
    | none, false => s!"whose instances may read {v}, a class whose MRO the pass can't compute")

/-- The model class of the model class `c`'s MRO that binds `a` twice (`boundTwice`), if the lookup
of `classMember` stops there. -/
def Models.boundTwiceIn? (ms : Models) (c : String × Array String) (a : String) :
    Option (String × Array String) :=
  match ms.info.mroOf (.model c.1 c.2) with
  | none => none
  | some mro => (mro.toList.findSome? fun
      | .model mm pp => match ms.info.classes[(mm, pp)]? with
        | some i =>
          if i.twice.contains a then some (some (mm, pp))
          else if i.fields.contains a || i.nested.contains a || i.classVars.contains a ||
              i.methods.contains a then some none
          else none
        | none => some none
      | .std _ => some none).join

/-- What the attribute `a` of what `r` stands for stands for, where `imported` says which
submodules the program has imported. Only a model module and a model class say what their
attributes are. An attribute of anything else, e.g. of a model function
(`lib.f.cache`, `lib.f.__name__`), is `.ambiguous`: the model doesn't say what the library's
object is. An attribute of a `.denied` member is `.denied` too. -/
def Models.attrRef (ms : Models) (imported : String → Bool) : ModelRef → String → ModelRef
  | .module mm, a => ms.moduleMember imported mm a
  | .cls cm cp, a => ms.classMember (cm, cp) a
  | .denied, _ => .denied
  | _, _ => .ambiguous

/-- The names of module `mi` that some binding, in any scope, ties to a model module or a model
class: an import of a model module or of one of its members, or an assignment from such a name. -/
def tiedNames (ms : Models) (mi : ModuleInfo) : Std.HashSet String := Id.run do
  let mut tied : Std.HashSet String := {}
  for n in mi.nodes do
    match n with
    | .stmt (.Import _ as) =>
      for a in as.val do
        let .mk_alias _ name asname := a
        if ms.isModuleOrPackage name.val then
          tied := tied.insert ((asname.val.map (·.val)).getD ((name.val.splitOn ".").headD name.val))
    | .stmt (.ImportFrom _ mod as _) =>
      let m := (mod.val.map (·.val)).getD ""
      if ms.isModuleOrPackage m then
        for a in as.val do
          let .mk_alias _ name asname := a
          tied := tied.insert ((asname.val.map (·.val)).getD name.val)
    | _ => pure ()
  -- An assignment from a tied name ties the names it binds, through a worklist over the names
  -- that each name's assignments bind.
  let targets : Std.HashMap String (Array String) := mi.nodes.foldl (fun acc n => match n with
    | .stmt (.Assign _ ts v _) => match attrChain v with
      | some (r0, _) => ts.val.foldl (fun acc t => match t with
        | .Name _ x _ => acc.alter r0 (·.getD #[] |>.push x.val)
        | _ => acc) acc
      | none => acc
    | _ => acc) {}
  let mut work := tied.toArray
  -- Each name enters the worklist once, when it is tied: at most the tied names and the targets.
  let bound := tied.size + targets.fold (fun n _ ts => n + ts.size) 0 + 1
  for _ in [0:bound] do
    let some x := work.back? | break
    work := work.pop
    for t in targets.getD x #[] do
      if !tied.contains t then
        tied := tied.insert t
        work := work.push t
  return tied

/-- The modules that the top-level statements of module `mi` load, each with the offset where the
first statement that loads it ends: `import p.q` and `from p.q import x` load `p` and `p.q`, and
`from p import q` loads `p.q` when it is a module. -/
def submoduleImports (mi : ModuleInfo) : Std.HashMap String Nat := Id.run do
  let mut out : Std.HashMap String Nat := {}
  for st in mi.stmts do
    let at_ := st.ann.stop.byteIdx
    let names : Array String := match st with
      | .Import _ as => as.val.map fun | .mk_alias _ n _ => n.val
      | .ImportFrom _ mod as lvl =>
        if (lvl.val.map (·.value.toNat)).getD 0 != 0 then #[] else
        let m := (mod.val.map (·.val)).getD ""
        #[m] ++ as.val.map fun | .mk_alias _ n _ => s!"{m}.{n.val}"
      | _ => #[]
    for n in names do
      let segs := n.splitOn "."
      for k in [2:segs.length + 1] do
        let q := ".".intercalate (segs.take k)
        if !(out.contains q) then out := out.insert q at_
  return out

/-- Whether a top-level statement of module `m` that ends before offset `pos` loads module `q`. -/
abbrev Imports := String → String → Nat → Bool

/-- What each module-level name stands for, as the PySpec models see it, by `(module, name)`. -/
abbrev RootRefs := Std.HashMap (String × String) (Option ModelRef)

/-- What a module-level name stands for while the pass resolves the names: not known yet
(`unset`), nothing to do with the models (`notModel`), or a meaning that the models give
(`model r`, `.ambiguous` included). -/
inductive NameMeaning where
  | unset
  | notModel
  | model (r : ModelRef)
  deriving BEq, Inhabited

/-- The join of two meanings: `unset` is the least, and two meanings that disagree are
`.ambiguous`, the greatest. -/
def NameMeaning.join : NameMeaning → NameMeaning → NameMeaning
  | .unset, x | x, .unset => x
  | .notModel, .notModel => .notModel
  | .model r, .model r' => if r == r' then .model r else .model .ambiguous
  | _, _ => .model .ambiguous

/-- What the module-level binding `b` of module `m` gives its name, when `meaning` says what the
module-level names stand for. -/
def bindingMeaning (p : ProgramInfo) (ms : Models) (imports : Imports)
    (meaning : String × String → NameMeaning) (m root : String) (b : Binding) : NameMeaning :=
  let ofOption : Option ModelRef → NameMeaning := fun | some r => .model r | none => .notModel
  match b.source with
  | .importModule pm =>
    if pm == root || pm.startsWith (root ++ ".") then
      ofOption (if ms.isModuleOrPackage root then some (.module root) else none)
    else
      -- `import p.q as r` binds `r` to the attribute `q` of `p`, as `p.q` reads it.
      let segs := pm.splitOn "."
      ofOption (if ms.isModuleOrPackage pm then
        some ((segs.drop 1).foldl (ms.attrRef (fun _ => true))
          (.module (segs.headD pm)))
      else none)
  | .importMember pm x =>
    if p.modules.contains pm then meaning (pm, x)
    -- `from p import q` imports the submodule `p.q` itself.
    else ofOption (if ms.isModuleOrPackage pm then
      some (ms.moduleMember (fun _ => true) pm x)
    else none)
  | .assign v => match attrChain v with
    | none => .notModel
    | some (r0, attrs) => match meaning (m, r0) with
      | .model r => .model (attrs.foldl (ms.attrRef (imports m · v.ann.start.byteIdx)) r)
      | other => other
  | _ => .notModel

/-- The module-level names whose meaning binding `b` of module `m` reads. -/
def bindingReads (p : ProgramInfo) (m : String) (b : Binding) : List (String × String) :=
  match b.source with
  | .importMember pm x => if p.modules.contains pm then [(pm, x)] else []
  | .assign v => match attrChain v with
    | some (r0, _) => [(m, r0)]
    | none => []
  | _ => []

/-- What the module-level name `root` of module `mi` stands for, when `meaning` says what the
module-level names stand for: the join of its bindings' meanings. A name that the models tie to
and that a function stores through `global` is `.ambiguous`. -/
def nameMeaning (p : ProgramInfo) (ms : Models) (imports : Imports)
    (meaning : String × String → NameMeaning) (mi : ModuleInfo) (root : String) : NameMeaning :=
  let j := (mi.scope.getD root #[]).foldl (fun (acc : NameMeaning) b =>
    acc.join (bindingMeaning p ms imports meaning mi.name root b)) NameMeaning.unset
  match j with
  | .model _ => if mi.globalStores.contains root then .model .ambiguous else j
  | _ => j

/-- What each module-level name of each program module stands for, as `nameMeaning` says: its
least fixpoint, which a worklist computes. A name's meaning only rises: from `unset` to
`notModel` or to a model value, and from either to `.ambiguous`. So it changes at most twice,
and each change puts back only the names whose bindings read it. A cycle of assignments that no
model enters, e.g. `node = node.next`, stays `notModel`, and a name still `unset` at the end, e.g.
in `x = y` and `y = x`, has nothing to do with the models either. If the worklist doesn't empty
within its bound, every name is `.ambiguous`. -/
def rootRefs (p : ProgramInfo) (ms : Models) (imports : Imports) (steps? : Option Nat := none) :
    RootRefs := Id.run do
  let names : Array (ModuleInfo × String) :=
    p.modules.fold (fun acc _ mi => mi.scope.fold (fun acc n _ => acc.push (mi, n)) acc) #[]
  let infos : Std.HashMap (String × String) ModuleInfo :=
    names.foldl (fun acc (mi, n) => acc.insert (mi.name, n) mi) {}
  -- The names whose bindings read each name.
  let readers : Std.HashMap (String × String) (Array (String × String)) :=
    names.foldl (fun acc (mi, n) => (mi.scope.getD n #[]).foldl (fun acc b =>
      (bindingReads p mi.name b).foldl (fun acc k => acc.alter k (·.getD #[] |>.push (mi.name, n)))
        acc) acc) {}
  let edges := readers.fold (fun s _ rs => s + rs.size) 0
  let mut meanings : Std.HashMap (String × String) NameMeaning := {}
  let mut work : Array (String × String) := names.map fun (mi, n) => (mi.name, n)
  for _ in [0:steps?.getD (3 * (names.size + edges) + 1)] do
    let some k := work.back? | break
    work := work.pop
    let some mi := infos[k]? | continue
    let current := meanings
    let r := nameMeaning p ms imports (fun k => current.getD k .unset) mi k.2
    if !(meanings.getD k .unset == r) then
      meanings := meanings.insert k r
      work := work ++ readers.getD k #[]
  if !work.isEmpty then
    return names.foldl (fun acc (mi, n) => acc.insert (mi.name, n) (some .ambiguous)) {}
  return meanings.fold (fun acc k r => acc.insert k (match r with
    | .model r => some r
    | _ => none)) {}

/-- What `e` stands for in module `m`, as the PySpec models see it. `roots` says what the
module-level names stand for (`rootRefs`), and `locals` are the names that `e`'s enclosing
function and class scopes bind. A name that the models tie to is ambiguous if it is a local, if
the module binds it nowhere at module level, or if a function stores it through `global`. -/
def modelRef (p : ProgramInfo) (ms : Models) (imports : Imports) (roots : RootRefs)
    (tied : Std.HashSet String) (m : String) (locals : Locals) (e : expr SourceRange) :
    Option ModelRef :=
  match attrChain e with
  | none => none
  | some (root, attrs) =>
    let unclear := match p.modules.get? m with
      | some mi => (mi.scope.getD root #[]).isEmpty || mi.globalStores.contains root
      | none => true
    if locals.contains root then
      if tied.contains root then some .ambiguous else none
    else if tied.contains root && unclear then some .ambiguous
    else
      (roots.getD (m, root) none).map fun r =>
        attrs.foldl (ms.attrRef (imports m · e.ann.start.byteIdx)) r

/-- The model class that `e` names in module `m`, if any. -/
def modelClassOf (p : ProgramInfo) (ms : Models) (imports : Imports) (roots : RootRefs)
    (tied : Std.HashSet String) (m : String) (locals : Locals) (e : expr SourceRange) :
    Option (String × Array String) :=
  match modelRef p ms imports roots tied m locals e with
  | some (.cls cm cp) => some (cm, cp)
  | _ => none

/-- The class's name in its module, `Outer.Inner`. -/
def qualName (c : String × Array String) : String := ".".intercalate c.2.toList

/-- The binary operator of the table. -/
def binOpOf : operator SourceRange → BinOp
  | .Add _ => .add | .Sub _ => .sub | .Mult _ => .mul | .MatMult _ => .matmul
  | .Div _ => .truediv | .FloorDiv _ => .floordiv | .Mod _ => .mod | .Pow _ => .pow
  | .LShift _ => .lshift | .RShift _ => .rshift | .BitAnd _ => .and | .BitOr _ => .or
  | .BitXor _ => .xor

/-- The operation of comparing `x` on `side` with `op`, if it has special methods. For `x in c`,
`c` may be a set or a dict, which use `x`'s `__hash__` and `__eq__`; `nodeOperations` narrows it
to `__eq__` when `c` is a list or a tuple display. -/
def compareOp (op : cmpop SourceRange) (side : Side) : Option Operation :=
  match op, side with
  | .Eq _, s => some (.compare .eq s) | .NotEq _, s => some (.compare .ne s)
  | .Lt _, s => some (.compare .lt s) | .LtE _, s => some (.compare .le s)
  | .Gt _, s => some (.compare .gt s) | .GtE _, s => some (.compare .ge s)
  | .In _, .right | .NotIn _, .right => some .contains
  | .In _, .left | .NotIn _, .left => some .hashKey
  | .Is _, _ | .IsNot _, _ => none

/-- The operation that the builtin `name` applies to its argument number `i`. -/
def builtinOp (name : String) (i : Nat) : Option Operation :=
  match name, i with
  | "len", 0 => some .len | "iter", 0 => some .iter | "next", 0 => some .next
  | "bool", 0 => some .truth | "str", 0 => some .str | "repr", 0 => some .repr
  | "ascii", 0 => some .repr | "format", 0 => some .format | "int", 0 => some .int
  | "float", 0 => some .float | "complex", 0 => some .complex | "hash", 0 => some .hash
  | "abs", 0 => some .abs | "round", 0 => some .round | "reversed", 0 => some .reversed
  | "bytes", 0 => some .bytes | "list", 0 => some .toList | "tuple", 0 => some .toList
  | "sorted", 0 => some .toList | "callable", 0 => some .callable | "print", _ => some .str
  | "divmod", 0 => some (.binary .divmod .left) | "divmod", 1 => some (.binary .divmod .right)
  | "set", 0 => some .iter | "frozenset", 0 => some .iter | "sum", 0 => some .iter
  | "enumerate", 0 => some .iter | "zip", _ => some .iter
  | _, _ => none

/-- The operations that node `n` applies to its direct operands, with each operand. `builtinOf`
says which builtin a callee names, if any. -/
def nodeOperations (builtinOf : expr SourceRange → Option String) :
    Node → Array (expr SourceRange × Operation)
  | .expr (.Call _ f args kws) =>
    let byName := match builtinOf f with
      -- `iter(x, sentinel)` calls `x`.
      | some "iter" => if args.val.size == 2 then (args.val.take 1).map (·, Operation.call)
        else (args.val.take 1).map (·, Operation.iter)
      | some name =>
        -- `str(x, encoding)`, `bytes(x, encoding)` and `int(x, base)` decode or parse `x`.
        if ["str", "bytes", "int"].contains name && (args.val.size ≥ 2 || !kws.val.isEmpty) then
          (args.val.take 1).map (·, Operation.decode)
        else args.val.zipIdx.filterMap fun (a, i) => (builtinOp name i).map (a, ·)
      | none => #[]
    let starred := args.val.filterMap fun
      | .Starred _ v _ => some (v, Operation.toList)
      | _ => none
    #[(f, .call)] ++ byName ++ starred
  | .expr (.BinOp _ l op r) =>
    let number : Bool := match l with
      | .Constant _ (.ConPos ..) _ | .Constant _ (.ConNeg ..) _ | .Constant _ (.ConFloat ..) _ => true
      | _ => false
    -- `s % x` formats `x` when `s` is a string, which may be the case unless `s` is a number.
    let rightOp := match op with
      | .Mod _ => if number then Operation.binary .mod .right else .formatPercent
      | op => .binary (binOpOf op) .right
    -- A dict view's `|`, `&`, `-` and `^` iterate the right operand, whatever it is, so `l` may
    -- iterate `r` unless it is a number.
    let iterates := !number && match op with
      | .BitOr _ | .BitAnd _ | .Sub _ | .BitXor _ => true
      | _ => false
    #[(l, .binary (binOpOf op) .left), (r, rightOp)] ++ (if iterates then #[(r, .iter)] else #[])
  | .expr (.Compare _ l ops rs) =>
    let operands := #[l] ++ rs.val
    ops.val.zipIdx.flatMap fun (op, i) =>
      let isSequence := match operands[i + 1]? with
        | some (.List ..) | some (.Tuple ..) => true
        | _ => false
      let leftOp : Option Operation := match compareOp op .left with
        | some .hashKey => if isSequence then some .eqElement else some .hashKey
        | o => o
      let a := leftOp.bind fun o => operands[i]?.map (·, o)
      let b := (compareOp op .right).bind fun o => operands[i + 1]?.map (·, o)
      a.toArray ++ b.toArray
  | .expr (.UnaryOp _ op v) => #[(v, match op with
      | .Not _ => .truth | .USub _ => .neg | .UAdd _ => .pos | .Invert _ => .invert)]
  | .expr (.BoolOp _ _ vs) => (vs.val.pop).map (·, .truth)
  | .expr (.IfExp _ c _ _) => #[(c, .truth)]
  | .expr (.Subscript _ v _ ctx) => #[(v, match ctx with
      | .Load _ => .getItem | .Store _ => .setItem | .Del _ => .delItem)]
  | .expr (.Attribute _ v _ ctx) => match ctx with
    | .Store _ => #[(v, .setAttr)]
    | .Del _ => #[(v, .delAttr)]
    | .Load _ => #[]
  | .expr (.FormattedValue _ v conv _) => #[(v, match conv with
      | .IntPos _ c => if c.val == 's'.toNat then .str else .repr
      | _ => .format)]
  | .expr (.Await _ v) => #[(v, .await)]
  | .expr (.Dict _ ks _) => ks.val.filterMap fun
      | .some_expr _ k => some (k, .hashKey)
      | _ => none
  | .expr (.Set _ es) => es.val.map fun
      | .Starred _ v _ => (v, .iter)
      | e => (e, .hashKey)
  | .expr (.List _ es _) | .expr (.Tuple _ es _) => es.val.filterMap fun
      | .Starred _ v _ => some (v, .toList)
      | _ => none
  | .expr (.ListComp _ _ gens) | .expr (.SetComp _ _ gens) | .expr (.DictComp _ _ _ gens)
  | .expr (.GeneratorExp _ _ gens) => gens.val.flatMap fun
      | .mk_comprehension _ _ it ifs isAsync =>
        #[(it, if isAsync.value != 0 then .asyncIter else .iter)] ++ ifs.val.map (·, .truth)
  | .stmt (.If _ c _ _) | .stmt (.While _ c _ _) | .stmt (.Assert _ c _) => #[(c, .truth)]
  | .stmt (.For _ _ it _ _ _) => #[(it, .iter)]
  | .stmt (.AsyncFor _ _ it _ _ _) => #[(it, .asyncIter)]
  | .stmt (.With _ items _ _) => items.val.map fun | .mk_withitem _ c _ => (c, .with)
  | .stmt (.AsyncWith _ items _ _) => items.val.map fun | .mk_withitem _ c _ => (c, .asyncWith)
  | .stmt (.Assign _ ts v _) =>
    if ts.val.any (fun | .Tuple .. | .List .. => true | _ => false) then #[(v, .iter)] else #[]
  -- `t[k] += v` reads `t[k]` before it writes it; the write is the target's `Subscript` node.
  -- The target's in-place method may use `v` as `t op v` does (`binary .right`), except that a
  -- dict's `t |= v` never calls `v.__ror__`: it reads `v.keys` and `v[k]`, or iterates `v`. The
  -- target may be a dict, so `|=` needs all of these. A dict view's `-=`, `&=` and `^=` iterate
  -- `v`, as its `-`, `&` and `^` do.
  | .stmt (.AugAssign _ t op v) =>
    (match t with
      | .Subscript _ obj _ _ => #[(obj, Operation.getItem)]
      | _ => #[]) ++
    (match op with
      | .Mod _ => #[(v, Operation.formatPercent)]
      | .BitOr _ => #[(v, .binary .or .right), (v, .iter), (v, .getItem)]
      | .Sub _ | .BitAnd _ | .BitXor _ => #[(v, .binary (binOpOf op) .right), (v, .iter)]
      | op => #[(v, .binary (binOpOf op) .right)])
  | .stmt (.ClassDef _ _ _ _ body _ _) => body.val.filterMap fun
      | .Assign _ _ v _ => some (v, .classAttribute)
      | .AnnAssign _ _ _ ⟨_, some v⟩ _ => some (v, .classAttribute)
      | _ => none
  | _ => #[]

/-- What the rules for PySpec models compute once per check: which submodules each module loads
(`imports`), what each module-level name stands for (`roots`), and the model classes whose
instances may read a denied member, or whose MRO the pass can't compute (`classDenials`). -/
structure ModelNames where
  imports : Imports
  roots : RootRefs
  classDenials : Std.HashMap (String × Array String) (Rule × String) := {}

/-- The `ModelNames` of program `p`, where `denials` are the name rules' `modelImportDenials`. -/
def modelNames (p : ProgramInfo) (ms : Models)
    (denials : Std.HashMap (String × String) (Rule × String) := {}) : ModelNames :=
  let subs : Std.HashMap String (Std.HashMap String Nat) :=
    p.modules.fold (fun acc k mi => acc.insert k (submoduleImports mi)) {}
  -- A program package must not bind the submodule's name either, as `ImportFacts.read` says.
  let imports : Imports := fun k q pos =>
    let segs := q.splitOn "."
    let parent := ".".intercalate segs.dropLast
    let programBinds := p.modules.contains parent &&
      (p.imports.binds.getD parent {}).contains (segs.getLastD "")
    !programBinds && ((subs.getD k {})[q]?).any (· ≤ pos)
  if ms.table.modules.isEmpty then { imports, roots := {} }
  else { imports, roots := rootRefs p ms imports, classDenials := ms.classDenials denials }

/-- The declarations among `decls` that a call with the arguments `args` and `kws` may pick, or
all of them if none is left. A call's string arguments, positional or by keyword, rule out the
overloads whose parameter admits only other strings. A positional argument at or after the first
starred one binds to a parameter that the call doesn't show, so it rules out none. The call's
positional arguments start at the parameter `offset`, e.g. 1 for a class's `__init__`. -/
def pickedOverloads (decls : Array Specs.FunctionDecl) (args : Array (expr SourceRange))
    (kws : Array (keyword SourceRange)) (offset : Nat := 0) : Array Specs.FunctionDecl :=
  let admits (param : Option Specs.Arg) (a : expr SourceRange) : Bool := match a, param with
    | .Constant _ (.ConString _ v) _, some param =>
      let t := param.type
      !(t.idents.isEmpty && t.typedDicts.isEmpty && t.intLits.isEmpty && !t.stringLits.isEmpty) ||
        t.stringLits.contains v.val
    | _, _ => true
  let shown := args.takeWhile fun | .Starred .. => false | _ => true
  let picked := decls.filter fun d =>
    (shown.zipIdx.all fun (a, i) => admits d.args.args[i + offset]? a) &&
    kws.all fun
      | .mk_keyword _ k v => match k.val with
        | some k => admits ((d.args.args ++ d.args.kwonly).find? (·.name == k.val)) v
        | none => true
  if picked.isEmpty then decls else picked

/-! ## Program callables handed to the library (`model-callbacks`) -/

/-- The builtin classes, by full name, whose instances a parameter of a model callable may take
from the program whatever they are: scalars that the IR's requires clause tests by `isinstance`,
so that no callable passes such a parameter. `Exception` isn't one: an exception carries any
objects in its `args` and its attributes. A program subclass of one of them may define no
`__call__` (`checkClasses`). -/
def callbackScalarNames : List String :=
  ["builtins.int", "builtins.float", "builtins.complex", "builtins.bytes", "builtins.str",
   "builtins.bool", "builtins.bytearray", "_types.NoneType"]

/-- The qualifiers of a TypedDict's item type, by full name: `Required[T]`, `NotRequired[T]` and
`ReadOnly[T]` say whether the key may be missing or written, and `T` is the item's type. -/
def itemQualifierNames : List String :=
  ["typing.Required", "typing.NotRequired", "typing.ReadOnly", "typing_extensions.Required",
   "typing_extensions.NotRequired", "typing_extensions.ReadOnly"]

/-- `ty` without the qualifiers of `itemQualifierNames` around it, e.g. `str` for
`NotRequired[str]`; at most `fuel` of them. -/
def unqualified : Nat → Specs.SpecType → Specs.SpecType
  | 0, ty => ty
  | fuel + 1, ty =>
    match ty.idents.toList with
    | [si] =>
      if ty.size == 1 && itemQualifierNames.contains (toString si.name) then
        match si.args.toList with
        | [a] => unqualified fuel a
        | _ => ty
      else ty
    | _ => ty

/-- Whether the class `id` is a scalar atom for `model-callbacks`: a class of
`callbackScalarNames`, or a model class whose MRO holds no class with a metaclass of its own
(`stdHasMetaclass`). -/
def Models.scalarAtom (ms : Models) (id : PythonIdent) : Bool :=
  callbackScalarNames.contains (toString id) ||
    match ms.table.classOf? id with
    | some c => match ms.info.mroOf (.model c.module c.path) with
      | some mro => mro.all fun
        | .std n => !stdHasMetaclass n
        | .model .. => true
      | none => false
    | none => false

/-- The containers whose elements, keys and values the IR's requires clause tests (§12.3 of
docs/PythonToDyn.md, `py.allIn` and `py.allItems`), by full name: the sequences, with one type
argument, and the mappings, with two. -/
def schemaSequenceNames : List String :=
  ["builtins.list", "typing.List", "typing.Sequence", "typing.MutableSequence",
   "collections.abc.Sequence", "collections.abc.MutableSequence"]

/-- As `schemaSequenceNames`, for the mappings. -/
def schemaMappingNames : List String :=
  ["builtins.dict", "typing.Dict", "typing.Mapping", "typing.MutableMapping",
   "collections.abc.Mapping", "collections.abc.MutableMapping"]

/-- Whether a parameter of the PySpec type `ty` is schema-closed (`model-callbacks`): every part
of it, at every depth, is a scalar atom (`scalarAtom`) or a literal, a sequence or a mapping of
`schemaSequenceNames` or `schemaMappingNames` whose type arguments are schema-closed, or a
TypedDict whose members are; a qualifier of `itemQualifierNames`, e.g. `NotRequired[str]`, is
read as its argument. The IR's requires clause tests every element, key and value of such
a value, but not the undeclared keys of a TypedDict. -/
def Models.schemaClosed (ms : Models) (ty : Specs.SpecType) : Bool :=
  ty.size != 0 &&
  (ty.idents.attach.all fun ⟨si, _⟩ =>
    if si.args.isEmpty then ms.scalarAtom si.name
    else (if schemaSequenceNames.contains (toString si.name) ||
        itemQualifierNames.contains (toString si.name) then si.args.size == 1
      else schemaMappingNames.contains (toString si.name) && si.args.size == 2) &&
      si.args.attach.all fun ⟨a, _⟩ => ms.schemaClosed a) &&
  ty.typedDicts.attach.all fun ⟨td, _⟩ => td.fieldTypes.attach.all fun ⟨t, _⟩ => ms.schemaClosed t
termination_by sizeOf ty
decreasing_by
  · have h1 := Specs.SpecType.sizeOf_idents_lt_of_mem ‹si ∈ ty.idents›
    have h2 : sizeOf a < sizeOf si := by
      cases si with
      | mk n args =>
        have := Array.sizeOf_lt_of_mem ‹a ∈ args›
        simp only [Specs.SpecIdent.mk.sizeOf_spec]
        omega
    omega
  · have h1 := Specs.SpecType.sizeOf_typedDicts_lt_of_mem ‹td ∈ ty.typedDicts›
    have h2 : sizeOf t < sizeOf td := by
      have hz := ‹t ∈ td.fieldTypes›
      cases td with
      | mk fs ts rs =>
        have := Array.sizeOf_lt_of_mem hz
        simp only [Specs.SpecTypedDict.mk.sizeOf_spec] at this ⊢
        omega
    omega

/-- The element types of the sequences among the parts of `ty`, and the key and value types of its
mappings. -/
def sequenceElements (ty : Specs.SpecType) : Array Specs.SpecType :=
  ty.idents.filterMap fun si =>
    if schemaSequenceNames.contains (toString si.name) then si.args[0]? else none

/-- As `sequenceElements`, for the mappings' key and value types. -/
def mappingItems (ty : Specs.SpecType) : Array (Specs.SpecType × Specs.SpecType) :=
  ty.idents.filterMap fun si =>
    if schemaMappingNames.contains (toString si.name) then
      match si.args[0]?, si.args[1]? with
      | some k, some v => some (k, v)
      | _, _ => none
    else none

/-- Whether a parameter of the PySpec type `ty` takes any argument (`model-callbacks`): every part
of `ty` is a literal, a class of `callbackScalarNames` or a model class, without type arguments,
whose instances the IR's requires clause tests, so that no program callable passes it. A model
class whose MRO holds a class with a metaclass of its own (`stdHasMetaclass`), e.g.
`typing.Protocol`, may accept an instance by its methods, so it doesn't count. Any other
parameter, e.g. one whose type holds `Any`, `object`, a type variable, a lazy type, `Callable`, a
container or a TypedDict, takes only constants and displays of constants. -/
def Models.takesAnyArgument (ms : Models) (ty : Specs.SpecType) : Bool :=
  let ty := unqualified 4 ty
  ty.typedDicts.isEmpty && ty.size != 0 && ty.idents.all fun si => si.args.isEmpty && ms.scalarAtom si.name

/-- Whether `e` is a constant, or a display of constants at any depth, e.g. `[1, ("a", None)]`:
what a parameter that may hold a callable takes (`model-callbacks`). -/
def isConstantDisplay (e : expr SourceRange) : Bool :=
  (walkExpr #[] e).all fun
    | .expr (.Constant ..) | .expr (.Tuple ..) | .expr (.List ..) | .expr (.Set ..)
    | .expr (.Dict ..) | .expr (.UnaryOp _ (.USub _) (.Constant ..)) => true
    | _ => false

/-- Whether the argument `a` may reach a parameter of the PySpec type `ty` (`model-callbacks`):
any argument if `ty` is scalar (`takesAnyArgument`); a constant or a display of constants at any
parameter; and at a schema-closed parameter (`schemaClosed`), a display whose parts are admitted
at the types of their positions, where a TypedDict position takes only a dict display whose keys
are literal strings that the TypedDict declares, or a container passed by name that `byName`
admits. The
fuel, e.g. the number of the argument's nodes, bounds the depth of the walk. -/
def Models.argumentAdmitted (ms : Models) (byName : String → Specs.SpecType → Bool) :
    Nat → Specs.SpecType → expr SourceRange → Bool
  | 0, _, _ => false
  | fuel + 1, ty, a =>
    let ty := unqualified 4 ty
    ms.takesAnyArgument ty || isConstantDisplay a || (ms.schemaClosed ty && match a with
      | .Name _ x _ => ty.typedDicts.isEmpty && byName x.val ty
      | .List _ es _ | .Tuple _ es _ | .Set _ es =>
        (sequenceElements ty).any fun e => es.val.all (ms.argumentAdmitted byName fuel e ·)
      | .Dict _ ks vs =>
        let pairs := ks.val.toList.zip vs.val.toList
        (ty.typedDicts.any fun td => pairs.all fun (k, v) => match k with
          | .some_expr _ (.Constant _ (.ConString _ s) _) => match td.fields.findIdx? (· == s.val) with
            | some j => (td.fieldTypes[j]?).any (ms.argumentAdmitted byName fuel · v)
            | none => false
          | _ => false) ||
        ((mappingItems ty).any fun (kt, vt) => pairs.all fun (k, v) =>
          (match k with
            | .some_expr _ k => ms.argumentAdmitted byName fuel kt k
            | .missing_expr _ => false) && ms.argumentAdmitted byName fuel vt v)
      | _ => false)

/-- The ranges of the names in the argument `a` of a call at which `argumentAdmitted` may take a
container passed by name: `a` itself, if it is a name, and the names among the elements of a
display, through displays only, a dict display's keys and values included. The walk stops at any
other expression, e.g. a call, and at `*x` and `**x`. The fuel, e.g. the number of the argument's
nodes, bounds the depth of the walk. -/
def argumentNamePositions : Nat → expr SourceRange → Array SourceRange
  | 0, _ => #[]
  | fuel + 1, a => match a with
    | .Name r _ _ => #[r]
    | .List _ es _ | .Tuple _ es _ | .Set _ es => es.val.flatMap (argumentNamePositions fuel ·)
    | .Dict _ ks vs => (ks.val.zip vs.val).flatMap fun
      | (.some_expr _ k, v) => argumentNamePositions fuel k ++ argumentNamePositions fuel v
      | (.missing_expr _, _) => #[]
    | _ => #[]

/-- The reads of names in the value `v` that `v` may be or hold: `v` itself if it is a name, and the
names inside a display, a starred expression, a branch of a conditional expression or of `and` and
`or`, a walrus's value, and the receiver of a subscript or of an attribute load, e.g. `x` in
`[x, 1]`, `a if c else x`, `x[0]` or `x.nxt`, but not `x` in `f(x)` or `x + 1`. The fuel, e.g. the number of the value's nodes, bounds the depth
of the walk. -/
def heldReads : Nat → expr SourceRange → Array SourceRange
  | 0, _ => #[]
  | fuel + 1, v => match v with
    | .Name r _ (.Load _) => #[r]
    | .List _ es _ | .Tuple _ es _ | .Set _ es | .BoolOp _ _ es => es.val.flatMap (heldReads fuel ·)
    | .Dict _ ks vs =>
      (ks.val.flatMap fun
        | .some_expr _ k => heldReads fuel k
        | .missing_expr _ => #[]) ++ vs.val.flatMap (heldReads fuel ·)
    | .Starred _ e _ | .NamedExpr _ _ e | .Subscript _ e _ _ | .Attribute _ e _ _ => heldReads fuel e
    | .IfExp _ _ a b => heldReads fuel a ++ heldReads fuel b
    | _ => #[]

/-- The argument positions of a call with the arguments `args` and `kws`, by their ranges: those
of `argumentNamePositions` in each positional argument other than `*x`, and in each keyword
argument's value other than `**x`. -/
def callNamePositions (args : Array (expr SourceRange)) (kws : Array (keyword SourceRange)) :
    Std.HashSet (Nat × Nat) :=
  let values := args.filter (!· matches .Starred ..) ++ kws.filterMap fun
    | .mk_keyword _ k v => if k.val.isSome then some v else none
  values.foldl (fun s v => (argumentNamePositions ((walkExpr #[] v).size + 1) v).foldl
    (fun s r => s.insert (r.start.byteIdx, r.stop.byteIdx)) s) {}

/-- The index of the first of `rs`, which are sorted by their ranges' starts, whose range starts at
or after byte `pos`, by binary search; `rs.size` if there is none. -/
def firstStartingAt {α : Type} (rs : Array (SourceRange × α)) (pos : Nat) : Nat :=
  go 0 rs.size
where
  /-- The search in `[lo, hi)`. -/
  go (lo hi : Nat) : Nat :=
    if lo < hi then
      let mid := (lo + hi) / 2
      if (rs[mid]?.map (·.1.start.byteIdx)).getD pos < pos then go (mid + 1) hi else go lo mid
    else lo
  termination_by hi - lo

/-- The name at the root of an attribute or a subscript chain, with its range, e.g. `buf` in
`buf[0].items`; `none` for a chain rooted elsewhere, e.g. at a call. -/
def chainRoot : expr SourceRange → Option (String × SourceRange)
  | .Name r x _ => some (x.val, r)
  | .Attribute _ v _ _ | .Subscript _ v _ _ => chainRoot v
  | _ => none

/-- Whether `e` is a list, tuple, set or dict display, whose `__contains__` is a builtin's. -/
def isDisplay : expr SourceRange → Bool
  | .List .. | .Tuple .. | .Set .. | .Dict .. => true
  | _ => false

/-- The methods of the builtin containers that read the receiver and change nothing, whose call
on a container passed by name is a pure read (`model-callbacks`). -/
def pureMethods : List String := ["keys", "values", "items", "get", "count", "index", "copy"]

/-- The builtins that consume an iterable at once, so that a comprehension passed to one runs
before the call returns (`model-callbacks`): the eager builtins of CMPR-4 (`eagerBuiltins`), and
`len`. -/
def callbackEagerBuiltins : List String := eagerBuiltins ++ ["len"]

/-- The methods of the builtin containers that store their arguments in the receiver, e.g.
`append`: a call of one on a value that the models give writes into it (`model-callbacks`). -/
def mutatingMethods : List String :=
  ["append", "extend", "insert", "add", "update", "setdefault", "__setitem__", "appendleft",
   "extendleft", "symmetric_difference_update"]

/-- The arguments of a call, `args` and `kws`, that a parameter of the model callable `d` may
receive although `argumentAdmitted` doesn't admit them there, each with the parameter's name;
`byName` says which names a schema-closed parameter takes. The call's
positional arguments start at `d`'s parameter `offset`, e.g. 1 for a class's `__init__`, whose
`self` the call doesn't pass. A starred argument `*x` may fill every positional parameter from its
position on, and so may each later positional argument; `**x` may fill every parameter. A
positional argument past the parameters, and a keyword that no parameter takes, count as at a
parameter that takes only constants. -/
def Models.callbackArguments (ms : Models) (d : Specs.FunctionDecl) (offset : Nat)
    (args : Array (expr SourceRange)) (kws : Array (keyword SourceRange))
    (byName : String → Specs.SpecType → Bool := fun _ _ => false) :
    Array (expr SourceRange × String) := Id.run do
  let pos := d.args.args.extract offset d.args.args.size
  let kwargsTypes : Array Specs.SpecType := match d.args.kwargs with
    | some (_, .each t) => #[t]
    | some (_, .unpacked t) => t.typedDicts.flatMap (·.fieldTypes)
    | none => #[]
  let keywordType (k : String) : Option Specs.SpecType :=
    match (pos ++ d.args.kwonly).find? (·.name == k) with
    | some p => some p.type
    | none => match d.args.kwargs with
      | some (_, .each t) => some t
      | some (_, .unpacked t) => t.typedDicts[0]?.bind fun td =>
        (td.fields.findIdx? (· == k)).bind (td.fieldTypes[·]?)
      | none => none
  let takes (ts : Array Specs.SpecType) : Bool := !ts.isEmpty && ts.all ms.takesAnyArgument
  -- An argument that the parameters of `ts` all take, as `argumentAdmitted` says; a constant or a
  -- display of constants also where no parameter takes it.
  let admitted (ts : Array Specs.SpecType) (v : expr SourceRange) : Bool :=
    isConstantDisplay v || (!ts.isEmpty && ts.all (ms.argumentAdmitted byName ((walkExpr #[] v).size + 1) · v))
  let mut out : Array (expr SourceRange × String) := #[]
  let mut star : Option Nat := none
  for (a, i) in args.zipIdx do
    let (v, s) := match a with
      | .Starred _ v _ => (v, some (star.getD i))
      | a => (a, star)
    star := s
    let reach := match s with
      | some s => (pos.extract s pos.size).map (·.type)
      | none => (pos[i]?.map (·.type)).toArray
    -- A starred argument's elements reach the parameters: only scalar ones take any.
    let ok := match a with
      | .Starred .. => takes reach || isConstantDisplay v
      | _ => admitted reach v
    if !ok then
      out := out.push (v, match s, pos[i]? with
        | none, some p => p.name
        | none, none => "an extra positional parameter"
        | some _, _ => "every parameter that a starred argument may fill")
  for kw in kws do
    let .mk_keyword _ k v := kw
    match k.val with
    | some k =>
      if !admitted (keywordType k.val).toArray v then out := out.push (v, k.val)
    | none =>
      if !takes ((pos ++ d.args.kwonly).map (·.type) ++ kwargsTypes) && !isConstantDisplay v then
        out := out.push (v, "every parameter that **x may fill")
  return out

/-- The rejections of module `mi` by the rules for PySpec models. `c` is the module's name
context, which says what a decorator stands for, and `reachable` says whether a model value may
reach the module. -/
def checkModels (p : ProgramInfo) (ms : Models) (names : ModelNames) (c : NameContext)
    (mi : ModuleInfo) (reachable := true) : Array Rejection := Id.run do
  if ms.table.modules.isEmpty then return #[]
  let m := mi.name
  let ns := mi.nodes
  let locals := enclosingLocals ns
  let tied := tiedNames ms mi
  -- The objects of `getattr` and `hasattr` calls are arguments, not bases of attribute reads.
  let objects := attrReadObjects ns
  let fuel := p.modules.fold (fun n _ mi => n + mi.nodes.size) 2
  let rej rule r message : Rejection := { rule, module := m, message, range := r }
  let key (r : SourceRange) := (r.start.byteIdx, r.stop.byteIdx)
  let imports := names.imports
  let roots := names.roots
  let denials := c.modelImportDenials
  let refOf (l : Locals) (e : expr SourceRange) := modelRef p ms imports roots tied m l e
  let classOf (l : Locals) (e : expr SourceRange) :=
    modelClassOf p ms imports roots tied m l e
  -- The builtin that each callee's name, or the name whose attribute a callee is, e.g. `list` in
  -- `list.append(xs, a)`, stands for, if any, resolved with one memo for the module, so that a
  -- chain of aliases is followed once (`resolveNameM`).
  let builtinNames : Std.HashMap String String := (ns.foldlM (init := {})
      fun (acc : Std.HashMap String String) (n : Node) => do
    let name? : Option String := match n with
      | .expr (.Call _ f _ _) => match calleeView f with
        | .Name _ x _ | .Attribute _ (.Name _ x _) _ _ => some x.val
        | _ => none
      | _ => none
    match name? with
    | some x =>
      if acc.contains x then pure acc else
      match ← resolveNameM p fuel m x with
      | .builtin b => pure (acc.insert x b)
      | .cls _ | .member .. | .outside .. | .oneOf _ | .unresolved => pure acc
    | none => pure acc).run' {}
  -- The builtin that a callee's name stands for in every scope that a read at the callee may
  -- resolve in: none when an enclosing scope binds the name. The positions that `isinstance` and
  -- `issubclass` allow a model class in read this view.
  let builtinOf (l : Locals) : expr SourceRange → Option String
    | .Name _ n _ => if l.contains n.val then none else builtinNames[n.val]?
    | _ => none
  -- The builtin that a callee's name may stand for: also in a class body that binds the name,
  -- where the read may still get the module's binding (`Locals.mayBeModule`). The operations on
  -- fresh instances of model classes read this view.
  let mayBuiltinOf (l : Locals) : expr SourceRange → Option String
    | .Name _ n _ =>
      if l.contains n.val && !l.mayBeModule n.val then none else builtinNames[n.val]?
    | _ => none
  let mut out : Array Rejection := #[]
  -- The ranges where a model class may stand, and those inside annotations.
  let mut allowed : Std.HashSet (Nat × Nat) := {}
  let mut inAnnotation : Std.HashSet (Nat × Nat) := {}
  -- The callees, with their calls' arguments.
  let mut callees : Std.HashMap (Nat × Nat) (Array (expr SourceRange) × Array (keyword SourceRange)) := {}
  -- The model functions whose attribute is read, which that read's rejection reports.
  let mut funcBases : Std.HashSet (Nat × Nat) := {}
  -- The bases of every attribute read.
  let mut attrBases : Std.HashSet (Nat × Nat) := {}
  -- The callees of the calls whose results the program discards: a call that is a whole
  -- expression statement gives the program no value.
  let mut discarded : Std.HashSet (Nat × Nat) := {}
  -- An instance of an open model class that outside code passes to a function or a method of
  -- the module may hold a value of a type that the pass doesn't follow, as when the program
  -- calls the class: also inside a container, a field of a program class or a TypedDict, or a
  -- string annotation (`openParts`).
  let modelParts (a : expr SourceRange) : Array (SourceRange × String) :=
    (openParts p m a).filterMap fun x => match x.reason with
      | .openModelClass why => some (if x.module == m then x.range else a.ann, why)
      | _ => none
  -- A string that spells a dotted name stands for that name; any other string is rejected.
  let openModelParts (a : expr SourceRange) : Array (SourceRange × String) :=
    modelParts a ++ (openParts p m a).flatMap fun x => match x.reason with
      | .forwardReference text => match stringChain? x.range text with
        | some e => modelParts e
        | none => #[(x.range, s!"the string {text}, which the pass doesn't read as a type here")]
      | _ => #[]
  for (n, l) in ns.zip locals do
    let classes (e : expr SourceRange) := match e with
      | .Tuple _ es _ => es.val
      | e => #[e]
    for a in annotations n do
      inAnnotation := (walkExpr #[] a).foldl (fun s x => match x with
        | .expr x => s.insert (key x.ann)
        | _ => s) inAnnotation
    match n with
    | .stmt (.FunctionDef _ fname args body ..) | .stmt (.AsyncFunctionDef _ fname args body ..) =>
      -- A stub's parameters give the program no value.
      if !isStubBody body.val then
        let .mk_arguments _ posonly ps vararg kwonly _ kwarg _ := args
        for arg in posonly.val ++ ps.val ++ vararg.val.toArray ++ kwonly.val ++ kwarg.val.toArray do
          let .mk_arg _ pname a _ := arg
          let some a := a.val | continue
          for (range, why) in openModelParts a do
            out := out.push (rej .modelContract range s!"the parameter {pname.val} of {fname.val}, to which outside code may pass a value that holds an instance of an open PySpec model class: {why}")
    | .stmt (.ClassDef _ cname _ _ body decos _) =>
      -- A dataclass gets an `__init__` with a parameter for each field, e.g. `c: lib.C`, so outside
      -- code may pass an instance to it, as `W(lib.C())`. (`unmodelled-member` rejects a
      -- NamedTuple, the other class that gets such an `__init__`.) A decorator counts when it may
      -- be `@dataclass`, also through an alias (`dataclassesMayBe`).
      if decos.val.any fun d => (dataclassesMayBe c (decoratorCallee d)).contains "dataclass" then
        for st in body.val do
          let .AnnAssign _ (.Name _ fname _) a _ _ := st | continue
          for (range, why) in openModelParts a do
            out := out.push (rej .modelContract range s!"the field {fname.val} of {cname.val}, a parameter of the __init__ that the dataclass gets, to which outside code may pass a value that holds an instance of an open PySpec model class: {why}")
    | _ => pure ()
    match n with
    | .expr (.Attribute r v a ctx) =>
      attrBases := attrBases.insert (key v.ann)
      if let some (.func k) := refOf l v then
        funcBases := funcBases.insert (key v.ann)
        out := out.push (rej .modelNames r s!"{k}.{a.val}: the model of {k} doesn't define {a.val}")
      if let some c := classOf l v then
        allowed := allowed.insert (key v.ann)
        let text := s!"{qualName c}.{a.val}"
        match ctx with
        | .Store _ =>
          out := out.push (rej .rigidShapes r s!"{text} written: {qualName c} is a PySpec model class")
        | .Del _ => pure ()
        | .Load _ =>
          if let some (rule, source) := ms.classVarDenial denials c a.val then
            out := out.push (rej rule r s!"{text}, which the PySpec models bind to {source}")
          match ms.classMember c a.val with
          | .cls .. => pure ()
          -- A name that the class binds twice is reported as ambiguous, below.
          | .ambiguous => pure ()
          | _ =>
            if !ms.info.classDefines (.model c.1 c.2) a.val then
              out := out.push (rej .modelNames r s!"{text}: the model of {qualName c} doesn't define {a.val}")
      -- A class that a fresh instance reads, e.g. `C().Inner`.
      if let .Call _ f _ _ := v then
        if let some c := classOf l f then
          if let .cls .. := ms.classMember c a.val then
            out := out.push (rej .modelNames r s!"{qualName c}().{a.val}: a class of a PySpec model read through an instance")
    | .expr (.Call _ f args kws) =>
      allowed := allowed.insert (key f.ann)
      callees := callees.insert (key f.ann) (args.val, kws.val)
      if let some b := (builtinOf l f).filter (fun b => b == "isinstance" || b == "issubclass") then
        if let some t := args.val[1]? then
          allowed := (classes t).foldl (fun s x => s.insert (key x.ann)) allowed
          -- A metaclass other than `type` decides the test, e.g. `abc.ABCMeta` through
          -- `register`, or `typing._ProtocolMeta`, which raises for a protocol that isn't
          -- `@runtime_checkable`.
          for x in classes t do
            let some c := classOf l x | continue
            let why := match ms.info.mroOf (.model c.1 c.2) with
              | none => some "whose MRO the pass can't compute, so its metaclass may decide the test"
              | some mro => mro.findSome? fun (node : Model.ClassNode) => match node with
                | .std n =>
                  if stdHasMetaclass n then some s!"whose MRO holds {n}, whose metaclass decides the test"
                  else none
                | .model .. => none
            if let some why := why then
              out := out.push (rej .mroBypass x.ann s!"{b} with {qualName c}, {why}")
    | .expr (.Subscript r v _ _) =>
      if let some c := classOf l v then
        allowed := allowed.insert (key v.ann)
        out := out.push (rej .modelNames r s!"{qualName c}[...]: a PySpec model class is subscripted")
    | .stmt (.ClassDef _ _ bases _ _ _ _) =>
      allowed := bases.val.foldl (fun s b => s.insert (key b.ann)) allowed
    | .stmt (.Expr _ (.Call _ f _ _)) => discarded := discarded.insert (key f.ann)
    | .stmt (.Try _ _ hs _ _) | .stmt (.TryStar _ _ hs _ _) =>
      for h in hs.val do
        let .ExceptHandler _ ty name body := h
        if let some t := ty.val then
          allowed := (classes t).foldl (fun s x => s.insert (key x.ann)) allowed
          -- CGEN-10: a field that the handler reads from a caught instance of a model class
          -- has a closed type.
          if let some v := name.val then
            for x in classes t do
              let some c := classOf l x | continue
              -- `classDenials` rejects a class without an MRO wherever the program names it.
              let some mro := ms.info.mroOf (.model c.1 c.2) | continue
              for b in nodes body.val do
                let .expr (.Attribute r (.Name _ w _) a (.Load _)) := b | continue
                if w.val != v.val then continue
                let field := mro.toList.findSome? fun
                  | .model mm pp => (ms.info.classes[(mm, pp)]?.bind (·.fields[a.val]?)).map
                      fun f => (s!"{mm}.{".".intercalate pp.toList}", f)
                  | .std _ => none
                if let some (k, f) := field then
                  if let some why := modelTypeOpen ms.table ms.openness s!"the field {f.name} of {k}" .field f.type then
                    out := out.push (rej .modelContract r s!"{v.val}.{a.val}, a field of the caught PySpec model class {k}, whose value may be of a type that the pass doesn't follow: {why}")
    | _ => pure ()
  for (n, l) in ns.zip locals do
    match n with
    | .expr e@(.Name _ x (.Load _)) | .expr e@(.Attribute _ _ x (.Load _)) =>
      -- CGEN-10: a value that the models give the program has a closed type.
      match refOf l e with
      | some (.cls cm cp) =>
        if callees.contains (key e.ann) then
          let k := s!"{cm}.{qualName (cm, cp)}"
          if let some why := ms.openness.getD k none then
            out := out.push (rej .modelContract e.ann s!"the PySpec model class {k} called, whose instances may hold a value of a type that the pass doesn't follow: {why}")
      | some (.func k) =>
        -- A use other than a call is `model-names'`, below.
        if !callees.contains (key e.ann) then pure () else
        let decls := ms.funcs.getD k #[]
        let picked := match callees[key e.ann]? with
          | none => decls
          | some (args, kws) => pickedOverloads decls args kws
        let why := if picked.isEmpty then some s!"{k} has no declaration"
          else picked.findSome? fun d =>
            -- A discarded result that is None gives the program nothing.
            if discarded.contains (key e.ann) && isNoneOnly ms.table (irAliasFuel + 1) d.returnType
            then none
            else modelTypeOpen ms.table ms.openness s!"the return type of {k}" .returned d.returnType
        if let some why := why then
          out := out.push (rej .modelContract e.ann s!"the PySpec model callable {k} called, whose return value may hold a value of a type that the pass doesn't follow: {why}")
      | _ => pure ()
      match refOf l e with
      | some (.cls cm cp) =>
        -- A model class that stands anywhere else is used as a value.
        unless allowed.contains (key e.ann) || inAnnotation.contains (key e.ann) do
          out := out.push (rej .modelNames e.ann s!"the PySpec model class {qualName (cm, cp)} used as a value")
        -- An instance may read a denied class variable, e.g. `e.K` for `except lib.E as e`, where
        -- no rule sees what `e` is. An attribute read of the class itself is checked above.
        -- A class without an MRO is rejected also as an attribute's base: the rules can't look its
        -- attributes up.
        if let some (rule, why) := names.classDenials[(cm, cp)]? then
          unless attrBases.contains (key e.ann) && (ms.info.mroOf (.model cm cp)).isSome do
            out := out.push (rej rule e.ann s!"the PySpec model class {qualName (cm, cp)}, {why}")
      | some (.func k) =>
        -- A model function is only called: as a value, e.g. `call(lib.f)` or `[lib.f]`, it
        -- reaches code where the rules don't see what it is.
        unless callees.contains (key e.ann) || inAnnotation.contains (key e.ann) ||
            funcBases.contains (key e.ann) do
          out := out.push (rej .modelNames e.ann s!"the PySpec model function {k} used as a value")
      | some (.module mm) =>
        -- A model module is only the base of an attribute read: as a value, e.g. `[k]` after
        -- `k = lib` or `getattr(k, "sub")`, it reaches code where the rules don't see what it is.
        -- The name rules reject a name or a chain that an import binds (`modulePath?`).
        unless (attrBases.contains (key e.ann) && !objects.contains (key e.ann)) ||
            (modulePath? c e).isSome do
          out := out.push (rej .moduleValue e.ann s!"the PySpec model module {mm} used as a value")
      | some .alias =>
        unless inAnnotation.contains (key e.ann) do
          out := out.push (rej .modelNames e.ann s!"{x.val}, a type alias of a PySpec model, used outside an annotation")
      | some .ambiguous =>
        -- Reported once, where the chain becomes ambiguous.
        let inner : Bool := match e with
          | .Attribute _ v _ _ => match refOf l v with
            | some .ambiguous | some (.func _) => true
            | _ => false
          | _ => false
        unless inner do
          let twice : Option (String × Array String) := match e with
            | .Attribute _ v _ _ => match refOf l v with
              | some (.cls cm cp) => ms.boundTwiceIn? (cm, cp) x.val
              | _ => none
            | _ => none
          let message := match twice with
            | some k => s!"{x.val} is bound twice in the PySpec model class {k.1}.{qualName k}, and the pass can't tell which binding holds"
            | none => s!"{x.val} may stand for a PySpec model module or class, and the pass can't tell which"
          out := out.push (rej .modelNames e.ann message)
      | _ => pure ()
    | _ => pure ()
    -- `x.__init__()` through an instance, e.g. of a model class, gives the value that `__init__`
    -- returns, None, about which the IR states nothing. A call through the class, `C.__init__(x)`,
    -- is a model callable's call, above.
    if let .expr (.Call r f@(.Attribute _ v a _) _ _) := n then
      if a.val == "__init__" && (classOf l v).isNone && !discarded.contains (key f.ann) then
        out := out.push (rej .modelContract r s!"__init__ called through an instance, and its value kept: it may be the __init__ of a PySpec model class, which returns None, about which the IR states nothing")
    -- An operation on a fresh instance of a model class, `C(...)`, also `getattr(lib, "C")(...)`.
    -- A class whose model MRO declares `__new__` may give an instance of another class, so the
    -- rule doesn't decide its operations: `model-special-methods`, the analysis-based rule, does.
    for (operand, op) in nodeOperations (mayBuiltinOf l) n do
      let fresh := match operand with
        | .Call _ f _ _ => (classOf l (calleeView f)).filter (!ms.info.declaresNew ·)
        | _ => none
      if let some c := fresh then
        let r := match n with
          | .stmt s => s.ann
          | .expr e => e.ann
        match ms.info.mroOf (.model c.1 c.2) with
        | none =>
          out := out.push (rej .modelSpecialMethods r s!"{op.text} on an instance of {qualName c}, whose MRO the pass can't compute")
        | some mro =>
          unless ms.info.admitsOperation mro op do
            let (methods, all) := op.methods
            let why := if methods.isEmpty then "the pass admits it on no instance of a model class"
              else if all then
                s!"CPython uses {", ".intercalate methods.toList}, and the model classes of its MRO don't define them all"
              else
                s!"CPython looks up {methods[0]?.getD "a special method"} first, and no model class of its MRO defines it"
            out := out.push (rej .modelSpecialMethods r s!"{op.text} on an instance of {qualName c}: {why}")
  -- `model-callbacks`: a model call, and a write into a value that the models give, take only
  -- constants and displays of constants wherever a program callable could reach the library.
  -- A call of a model class or function, whatever its declared result: a value declared `int` may
  -- be an instance of a library subclass that takes attributes, or that adds a reflected operator,
  -- e.g. `__radd__`, which `x += lib.count()` may run.
  let modelCall : expr SourceRange → Bool
    | .Call _ f _ _ => match refOf {} (calleeView f) with
      | some (.func _) | some (.cls ..) => true
      | _ => false
    | _ => false
  -- The model calls, sorted by their starts.
  let modelCalls : Array (SourceRange × Unit) := sortArray (ns.filterMap fun
      | .expr e@(.Call ..) => if modelCall e then some (e.ann, ()) else none
      | _ => none) (·.1.start.byteIdx < ·.1.start.byteIdx)
  -- Whether `v` holds one of these calls anywhere, e.g. `lib.mk()`, `[lib.mk()]`, `lib.mk_list()[0]`
  -- or `wrap(lib.mk())`. Such a call starts in `v`'s range and ends in it; a call that starts where `v`
  -- starts and ends after it holds `v`, and only those come before the answer.
  let holdsModelCall (v : expr SourceRange) : Bool := Id.run do
    for j in [firstStartingAt modelCalls v.ann.start.byteIdx:modelCalls.size] do
      let some (c, _) := modelCalls[j]? | return false
      if c.start.byteIdx ≥ v.ann.stop.byteIdx then return false
      if c.stop.byteIdx ≤ v.ann.stop.byteIdx then return true
    return false
  -- The starts of the names that a binding may give a value that the models give: every name in the
  -- target of an assignment, chained or not, of an annotated or augmented assignment and of a
  -- walrus whose value holds a model call anywhere (`holdsModelCall`), and of a `for`, a
  -- comprehension and a `with` whose iterable or context does. Positions in a target aren't
  -- matched: both `c` and `e` of `c, e = lib.mk(), 0` count.
  let storedNames (t : expr SourceRange) : Array Nat := (walkExpr #[] t).filterMap fun
    | .expr (.Name r _ (.Store _)) => some r.start.byteIdx
    | _ => none
  -- The bindings that a node makes, each as its target and the value that it binds.
  let bindings (n : Node) : Array (expr SourceRange × expr SourceRange) := match n with
    | .stmt (.Assign _ ts v _) => ts.val.map (·, v)
    | .stmt (.AnnAssign _ t _ v _) => v.val.toArray.map (t, ·)
    | .stmt (.AugAssign _ t _ v) | .expr (.NamedExpr _ t v) => #[(t, v)]
    | .stmt (.For _ t it _ _ _) | .stmt (.AsyncFor _ t it _ _ _) => #[(t, it)]
    | .stmt (.With _ items _ _) | .stmt (.AsyncWith _ items _ _) => items.val.filterMap fun
      | .mk_withitem _ c t => t.val.map (·, c)
    | .expr (.ListComp _ _ gens) | .expr (.SetComp _ _ gens) | .expr (.DictComp _ _ _ gens)
    | .expr (.GeneratorExp _ _ gens) => gens.val.map fun
      | .mk_comprehension _ t it _ _ => (t, it)
    | _ => #[]
  let modelTargets : Std.HashSet Nat :=
    ns.foldl (fun s n => (bindings n).foldl (fun s (t, v) =>
      if holdsModelCall v then (storedNames t).foldl (·.insert ·) s else s) s) {}
  -- The reads of a name that may get one of these bindings, e.g. of `buf` after
  -- `buf = lib.get_buffer()`, by their starts: such a read may give a value that the models give.
  -- A read gets the bindings that CPython 3.12 resolves it to (`readsWith`), so a binding of the
  -- same name in another scope doesn't change it, and a read in a class body gets the class's
  -- bindings and the module's. The target of `x += v` reads `x` too. A binding whose value may be
  -- or hold such a read (`heldReads`), e.g. `y = x` or `for y in x`, is one of these bindings too,
  -- and so on: one pass over the reads and these copies.
  let augTargets : Std.HashSet Nat := ns.foldl (fun s n => match n with
    | .stmt (.AugAssign _ (.Name r _ _) _ _) => s.insert r.start.byteIdx
    | _ => s) {}
  -- Each read, with the name, the scope that it resolves in, and the starts of the bindings that it
  -- may get, which `readsWith` computes once for each name and scope: the reads and the bindings by
  -- that pair, and for each binding, the pairs whose reads may get it.
  let reads := readsWith (·.map (·.range.start.byteIdx)) mi.stmts ns mi.scopes augTargets
  let groupReads : Std.HashMap (Nat × String) (Array Nat) := reads.foldl (fun m (r, x, scope, _) =>
    m.alter (scope, x) (·.getD #[] |>.push r.start.byteIdx)) {}
  let groupBindings : Std.HashMap (Nat × String) (Array Nat) := reads.foldl (fun m (_, x, scope, bs) =>
    if m.contains (scope, x) then m else m.insert (scope, x) bs) {}
  let groupsOf : Std.HashMap Nat (Array (Nat × String)) := groupBindings.fold (fun m g bs =>
    bs.foldl (fun m b => m.alter b (·.getD #[] |>.push g)) m) {}
  let copies : Std.HashMap Nat (Array Nat) := ns.foldl (fun m n =>
    (bindings n).foldl (fun m (t, v) =>
      (heldReads ((walkExpr #[] v).size + 1) v).foldl (fun m r =>
        m.alter r.start.byteIdx (·.getD #[] ++ storedNames t)) m) m) {}
  let modelValueReads : Std.HashSet Nat := Id.run do
    let mut targets := modelTargets
    let mut queue : Array Nat := modelTargets.toArray
    let mut done : Std.HashSet (Nat × String) := {}
    let mut marked : Std.HashSet Nat := {}
    -- Each target joins the queue once, so the queue holds at most the targets of `modelTargets`
    -- and of the copies.
    let limit := queue.size + copies.fold (fun k _ ts => k + ts.size) 0 + 1
    let mut i := 0
    for _ in [0:limit] do
      let some t := queue[i]? | break
      i := i + 1
      for g in groupsOf.getD t #[] do
        if done.contains g then continue
        done := done.insert g
        for r in groupReads.getD g #[] do
          marked := marked.insert r
          for s in copies.getD r #[] do
            if !targets.contains s then
              targets := targets.insert s
              queue := queue.push s
    return marked
  let rootName := chainRoot
  -- Whether `v` may be a value that the models give: through a name or a chain that the rules
  -- resolve (`refOf`), other than a model module, whose attributes `rigid-shapes` keeps from being
  -- written, through a model call that it holds, e.g. `setattr(lib.count(), "a", f)`, or through a
  -- read of a name of `modelValueReads`.
  let modelReceiver (l : Locals) (v : expr SourceRange) : Bool :=
    match refOf l v with
    | some (.module _) => false
    | some _ => true
    | none => holdsModelCall v ||
      (rootName v).any fun (_, r) => modelValueReads.contains r.start.byteIdx
  let modelReceiverWrite (l : Locals) (t : expr SourceRange) : Bool :=
    (walkExpr #[] t).any fun
      | .expr (.Attribute _ v _ (.Store _)) | .expr (.Subscript _ v _ (.Store _)) => modelReceiver l v
      | _ => false
  -- The keys other than constants and displays of constants of the item stores in the target `t`
  -- into a value that the models give: an item store writes its key too, e.g. `f` in `d[f] = 1`.
  let modelWriteKeys (l : Locals) (t : expr SourceRange) : Array (expr SourceRange × String) :=
    (walkExpr #[] t).filterMap fun
      | .expr (.Subscript _ v k (.Store _)) =>
        if modelReceiver l v && !isConstantDisplay k then some (k, "") else none
      | _ => none
  let targetMessage := "a for, with or comprehension target that writes into a value that the PySpec models give: the values that it binds may not be constants, and the library may call them"
  -- A container passed by name, one that the program built and bound once to a display or, for a
  -- dict, to a dict comprehension, at a schema-closed parameter whose type is a container of
  -- scalars, e.g. `failed` for a `List[str]` parameter, isn't written after the call. A dict bound
  -- to a dict comprehension passes only at a parameter whose every part with type arguments is a
  -- mapping (`mappingOnly`). Inside the call, only
  -- its argument positions (`callNamePositions`) pass it; any other occurrence there counts as one
  -- outside the call, e.g. the second `d` of `take(d, keep(d))`. Its other occurrences are its
  -- binding, the receivers of its writes (a method call on it other than a pure one, an item or
  -- attribute store through it, or `+=`), all in the call's own scope, in statements before the
  -- call's own and outside every loop that encloses the call, and its pure reads, anywhere, lambdas included: the
  -- arguments of `isinstance` and `len`; an iteration over it; an operand of a chain of `in` and
  -- `not in` that is the chain's last or whose next operand is a constant or a display; a
  -- subscript load; and a call of one of its `pureMethods`. No read gives a name or another call
  -- the container, a view or a copy of it: a scalar read (a subscript load, or `get`, `count` or
  -- `index`) stands only in a comparison, a `not`, `and` or `or`, or a test, and a view or a copy
  -- only as an iteration's source, a comparison's operand or a whole statement. A read inside a
  -- comprehension stands in one that an eager builtin consumes at once (`callbackEagerBuiltins`).
  -- The names that are exactly the argument of `len`, or the first argument of `isinstance`.
  let markerNames : Std.HashSet (Nat × Nat) := ns.foldl (fun s n => match n with
    | .expr (.Call _ (.Name _ g _) as _) =>
      match (as.val[0]? : Option (expr SourceRange)) with
      | some (.Name r _ _) =>
        if (g.val == "len" && as.val.size == 1) || g.val == "isinstance" then s.insert (key r) else s
      | _ => s
    | _ => s) {}
  -- The occurrences of each name, indexed once and sorted by start, so that a call reads only
  -- those in its function's body.
  let nameIndex : Std.HashMap String (Array (SourceRange × StrataPython.expr_context SourceRange)) :=
    let unsorted : Std.HashMap String (Array (SourceRange × StrataPython.expr_context SourceRange)) :=
      ns.foldl (fun acc n => match n with
        | .expr (.Name r y ctx) => acc.alter y.val (·.getD #[] |>.push (r, ctx))
        | _ => acc) {}
    unsorted.map fun _ os => sortArray os (·.1.start.byteIdx < ·.1.start.byteIdx)
  -- The bodies of the functions: a container passed by name is a function's local.
  let functionBodies : Std.HashSet (Nat × Nat) := ns.foldl (fun s n => match n with
    | .stmt (.FunctionDef _ _ _ body ..) | .stmt (.AsyncFunctionDef _ _ _ body ..) =>
      match blockRange? body.val with
      | some b => s.insert (key b)
      | none => s
    | _ => s) {}
  -- The pure reads of a name, by the name's range, each with the range of the read's value and
  -- whether that value is a scalar; and the slots where such a value may stand.
  let mut pureReads : Std.HashMap (Nat × Nat) (SourceRange × Bool) := {}
  -- Where a scalar value may stand: an operand of a comparison, a `not`, `and` or `or`, a test, or
  -- a whole statement.
  let mut scalarSlots : Std.HashSet (Nat × Nat) := {}
  -- Where a container's view or copy may stand: an iteration's source, a comparison's operand,
  -- or a whole statement.
  let mut viewSlots : Std.HashSet (Nat × Nat) := {}
  -- The comprehensions, and those that an eager builtin consumes at once.
  let mut comprehensions : Array SourceRange := #[]
  let mut eager : Std.HashSet (Nat × Nat) := {}
  for n in ns do
    match n with
    | .expr (.Compare _ l ops rs) =>
      for e in #[l] ++ rs.val do
        scalarSlots := scalarSlots.insert (key e.ann)
        viewSlots := viewSlots.insert (key e.ann)
      -- In a chain of `in` and `not in` only, an operand is a pure read itself when the operand
      -- after it, whose `__contains__` receives it, is a constant or a display, whose
      -- `__contains__` is a builtin's, or when no operand comes after it: another operand after
      -- it, e.g. an instance of a program class, may keep it, as in `"a" in xs in b`. An operand of
      -- any other comparison is no pure read: its neighbours' special methods see it.
      if ops.val.all (fun | .In _ | .NotIn _ => true | _ => false) then
        let operands := #[l] ++ rs.val
        for (e, i) in operands.zipIdx do
          if let .Name r _ _ := e then
            let leftOfBuiltin := (operands[i + 1]?).any fun right =>
              isConstantDisplay right || isDisplay right
            if i + 1 == operands.size || leftOfBuiltin then
              pureReads := pureReads.insert (key r) (r, true)
    | .expr (.UnaryOp _ (.Not _) v) => scalarSlots := scalarSlots.insert (key v.ann)
    | .expr (.BoolOp _ _ vs) => for v in vs.val do scalarSlots := scalarSlots.insert (key v.ann)
    | .expr (.IfExp _ c _ _) | .stmt (.If _ c _ _) | .stmt (.While _ c _ _) | .stmt (.Assert _ c _) =>
      scalarSlots := scalarSlots.insert (key c.ann)
    | .stmt (.Expr _ v) =>
      scalarSlots := scalarSlots.insert (key v.ann)
      viewSlots := viewSlots.insert (key v.ann)
    | .stmt (.For _ _ it _ _ _) | .stmt (.AsyncFor _ _ it _ _ _) =>
      viewSlots := viewSlots.insert (key it.ann)
      if let .Name r _ _ := it then pureReads := pureReads.insert (key r) (r, true)
    | .expr c@(.ListComp _ _ gens) | .expr c@(.SetComp _ _ gens) | .expr c@(.DictComp _ _ _ gens)
    | .expr c@(.GeneratorExp _ _ gens) =>
      comprehensions := comprehensions.push c.ann
      for g in gens.val do
        let .mk_comprehension _ _ it ifs _ := g
        viewSlots := viewSlots.insert (key it.ann)
        if let .Name r _ _ := it then pureReads := pureReads.insert (key r) (r, true)
        for c in ifs.val do scalarSlots := scalarSlots.insert (key c.ann)
    | .expr (.Call _ (.Name _ g _) as _) =>
      if callbackEagerBuiltins.contains g.val then
        for a in as.val do eager := eager.insert (key a.ann)
    | _ => pure ()
    match n with
    | .expr e@(.Subscript _ (.Name r _ _) _ (.Load _)) => pureReads := pureReads.insert (key r) (e.ann, true)
    | .expr e@(.Call _ (.Attribute _ (.Name r _ _) m _) _ _) =>
      if pureMethods.contains m.val then
        pureReads := pureReads.insert (key r) (e.ann, ["get", "count", "index"].contains m.val)
    | _ => pure ()
  -- The comprehensions that no eager builtin consumes at once, outermost first.
  let lazyComprehensions := outermost (comprehensions.filter fun c => !eager.contains (key c))
  -- Whether the occurrence at `r` is a pure read whose value stands where it may: the name is
  -- exactly the iteration's source, the operand, the subscript's base or the method's receiver.
  let pureRead (r : SourceRange) : Bool :=
    !withinAny lazyComprehensions r &&
    match pureReads[key r]? with
    | some (v, scalar) => v == r || (if scalar then scalarSlots else viewSlots).contains (key v)
    | none => false
  -- The innermost statement around each call, by the call's range. One pass with a stack of the
  -- open statements; each pop removes one statement, so the pops take one step per statement and
  -- one more per node. A decorator lies before its statement, in the one around it.
  let callStatements : Std.HashMap (Nat × Nat) SourceRange := Id.run do
    let mut stack : Array SourceRange := #[]
    let mut out : Std.HashMap (Nat × Nat) SourceRange := {}
    for n in ns do
      let r := match n with
        | .stmt s => s.ann
        | .expr e => e.ann
      for _ in [0:stack.size] do
        if stack.back?.any fun s => s.stop.byteIdx ≤ r.start.byteIdx then stack := stack.pop
        else break
      match n with
      | .stmt _ => stack := stack.push r
      | .expr (.Call ..) =>
        let around := (stack.back?.filter (within r ·)).orElse fun _ =>
          stack.pop.back?.filter (within r ·)
        if let some s := around then out := out.insert (key r) s
      | _ => pure ()
    return out
  -- The roots of the writes, by the root name's range, each with the write's range. A write by a
  -- method call spans its whole statement: CPython may run it after a call that comes later in the
  -- statement, e.g. `xs.append(f) if lib.g(xs) else None` runs `lib.g(xs)` first.
  let writeRoots : Std.HashMap (Nat × Nat) SourceRange := ns.foldl (fun acc n =>
    let add (e : expr SourceRange) (w : SourceRange) (acc : Std.HashMap (Nat × Nat) SourceRange) :=
      match e with
      | .Attribute .. | .Subscript .. => match rootName e with
        | some (_, r) => acc.insert (key r) w
        | none => acc
      | _ => acc
    match n with
    | .expr (.Call r (.Attribute _ v m _) _ _) =>
      if pureMethods.contains m.val && (v matches .Name ..) then acc
      else match rootName v with
        | some (_, rr) => acc.insert (key rr) ((callStatements.get? (key r)).getD r)
        | none => acc
    | .stmt s@(.Assign _ ts _ _) => ts.val.foldl (fun acc t => add t s.ann acc) acc
    | .stmt s@(.AnnAssign _ t _ _ _) => add t s.ann acc
    | .stmt s@(.Delete _ ts) => ts.val.foldl (fun acc t => add t s.ann acc) acc
    | .stmt s@(.AugAssign _ t _ _) => match t with
      | .Name r _ _ => acc.insert (key r) s.ann
      | t => add t s.ann acc
    | _ => acc) {}
  -- The values of the single-name assignments, by the target's range.
  let assigned : Std.HashMap (Nat × Nat) (expr SourceRange) := ns.foldl (fun acc n => match n with
    | .stmt (.Assign _ ts v _) => match ts.val with
      | #[.Name r _ _] => acc.insert (key r) v
      | _ => acc
    | .stmt (.AnnAssign _ (.Name r _ _) _ v _) => match v.val with
      | some v => acc.insert (key r) v
      | none => acc
    | _ => acc) {}
  let scalarContainer (ty : Specs.SpecType) : Bool :=
    ty.typedDicts.isEmpty && ty.idents.any (!·.args.isEmpty) && ty.idents.all fun si =>
      (si.args.isEmpty && ms.scalarAtom si.name) ||
      (((schemaSequenceNames.contains (toString si.name) && si.args.size == 1) ||
        (schemaMappingNames.contains (toString si.name) && si.args.size == 2)) &&
        si.args.all ms.takesAnyArgument)
  -- Whether every part of `ty` that has type arguments is a mapping.
  let mappingOnly (ty : Specs.SpecType) : Bool :=
    ty.idents.all fun si => si.args.isEmpty || schemaMappingNames.contains (toString si.name)
  -- For each name and each call, by its range: the innermost scope (`innerScope?`) that holds it,
  -- `none` at module level, and the outermost loop in that scope that holds it. One walk with a
  -- stack of the open scopes and loops, so that no call scans all the scopes or loops.
  let placed : Std.HashMap (Nat × Nat) (Option SourceRange × Option SourceRange) := Id.run do
    -- Each open scope or loop, with whether it is a scope.
    let mut stack : Array (SourceRange × Bool) := #[]
    let mut out : Std.HashMap (Nat × Nat) (Option SourceRange × Option SourceRange) := {}
    for n in ns do
      let r := match n with
        | .stmt s => s.ann
        | .expr e => e.ann
      for _ in [0:stack.size] do
        if stack.back?.any fun (s, _) => s.stop.byteIdx ≤ r.start.byteIdx then stack := stack.pop
        else break
      if n matches .expr (.Name ..) | .expr (.Call ..) then
        -- The innermost scope that holds `r`, and the first loop above it that holds `r`.
        let (scope, loop) := stack.foldl (fun (acc : Option SourceRange × Option SourceRange)
            (s, isScope) => if !within r s then acc
            else if isScope then (some s, none)
            else if acc.2.isNone then (acc.1, some s) else acc) (none, none)
        out := out.insert (key r) (scope, loop)
      match innerScope? n, n with
      | some s, _ => stack := stack.push (s, true)
      | none, .stmt l@(.For ..) | none, .stmt l@(.AsyncFor ..) | none, .stmt l@(.While ..) =>
        stack := stack.push (l.ann, false)
      | _, _ => pure ()
    return out
  let passedByName (call : SourceRange) (positions : Std.HashSet (Nat × Nat)) (x : String)
      (ty : Specs.SpecType) : Bool := Id.run do
    if !scalarContainer ty then return false
    -- The innermost scope that holds the call, and the outermost loop in it around the call.
    let some (scope, enclosing) := placed[key call]? | return false
    -- Only a function's locals: a module-level or class-level name takes only constants. The scan
    -- below reads only the call's scope, which is sound only because the rule `global-nonlocal`
    -- (BIND-1) rejects every `global` and `nonlocal`: through `global xs`, another function could
    -- write the list after the call.
    let some sc := scope | return false
    if !functionBodies.contains (key sc) then return false
    let inScope (r : SourceRange) : Bool := within r sc
    -- An occurrence in a scope nested in the call's scope.
    let nested (r : SourceRange) : Bool := placed[key r]?.any (·.1 != some sc)
    let mut binds := 0
    -- The occurrences in the call's scope, the function's body, which holds every occurrence
    -- that the check reads, nested scopes included.
    let occurrences := nameIndex.getD x #[]
    for i in [firstStartingAt occurrences sc.start.byteIdx:occurrences.size] do
      let some (r, ctx) := occurrences[i]? | break
      if r.start.byteIdx ≥ sc.stop.byteIdx then break
      if !inScope r || positions.contains (key r) || markerNames.contains (key r) then continue
      match ctx, writeRoots[key r]? with
      | _, some w =>
        if nested r || w.stop.byteIdx > call.start.byteIdx || enclosing.any (within w ·) then
          return false
      | .Store _, none =>
        if nested r then return false
        binds := binds + 1
        if r.stop.byteIdx > call.start.byteIdx then return false
        match assigned[key r]? with
        | some (.List ..) | some (.Dict ..) | some (.Set ..) => pure ()
        | some (.DictComp ..) => if !mappingOnly ty then return false
        | _ => return false
      | .Load _, none => if !pureRead r then return false
      | _, none => return false
    return binds == 1
  let mut callbackRanges : Std.HashSet (Nat × Nat) := {}
  for (n, l) in ns.zip locals do
    let mut found : Array (expr SourceRange × String) := #[]
    let mut callee := ""
    match n with
    | .expr e@(.Call cr f args kws) =>
      -- `setattr(o, "a", v)` writes `v` into `o`. In a module that a model value may reach, a
      -- call of `setattr` with a starred argument among its first three is rejected, whatever its
      -- receiver: the starred argument may hold the receiver, the name or the value, e.g.
      -- `setattr(*[o, "a", f])` or `setattr(o, *["a", f])`. Otherwise a value that isn't a
      -- constant, written into a receiver that may hold a value that the models give, is.
      if let some { kind := .write, receiver, .. } := attrCall? e then
        match (args.val.extract 0 3).find? (· matches .Starred ..), receiver, args.val[2]? with
        | some starred, _, _ =>
          if reachable then
            out := out.push (rej .modelCallbacks starred.ann "a setattr with a starred argument among its first three, in a module that a model value may reach: it may write a value that isn't a constant into a value that the PySpec models give, which the library may call")
        | none, some o, some v =>
          if modelReceiver l o && !isConstantDisplay v then found := #[(v, "")]
        | none, _, _ => pure ()
      let f := calleeView f
      -- A mutating method call on a value that the models give writes its arguments into it, and
      -- so does one through its builtin class, e.g. `list.append(xs, a)`, into its first argument.
      -- In a module that a model value may reach, such a call through the class with a starred
      -- first argument writes every argument, since the starred argument may hold the receiver.
      if let .Attribute _ v meth _ := f then
        if mutatingMethods.contains meth.val && (refOf l f).isNone then
          let all := args.val ++ kws.val.map (fun | .mk_keyword _ _ v => v)
          let written : Array (expr SourceRange) :=
            if (builtinOf l v).any (["list", "dict", "set"].contains ·) then
              match (args.val[0]? : Option (expr SourceRange)) with
              | some (.Starred ..) => if reachable then all else #[]
              | some r => if modelReceiver l r then all.extract 1 all.size else #[]
              | none => #[]
            else if modelReceiver l v then all else #[]
          for a in written do
            if !isConstantDisplay a then found := found.push (a, "")
      match refOf l f with
      | some (.func k) =>
        callee := toString k
        -- The call's argument positions, computed once for the call.
        let positions := callNamePositions args.val kws.val
        let byName := passedByName cr positions
        -- Every overload that the call may pick, as the return rule reads it.
        for d in pickedOverloads (ms.funcs.getD k #[]) args.val kws.val do
          found := found ++ ms.callbackArguments d 0 args.val kws.val byName
      | some (.cls cm cp) =>
        callee := s!"{cm}.{qualName (cm, cp)}"
        -- The `__init__` that the class's MRO finds first, or none: then every argument takes only
        -- constants.
        -- `classDenials` rejects a class without an MRO wherever the program names it; here such
        -- a class has no `__init__`, so every argument takes only constants.
        let mro := (ms.info.mroOf (.model cm cp)).getD #[]
        let inits := mro.toList.findSome? fun
          | .model mm pp => (ms.funcs[({ module := mm, path := pp, name := "__init__" } : FuncKey)]?)
          | .std _ => none
        match inits with
        | some ds =>
          let positions := callNamePositions args.val kws.val
          let byName := passedByName cr positions
          for d in pickedOverloads ds args.val kws.val 1 do
            found := found ++ ms.callbackArguments d 1 args.val kws.val byName
        | none =>
          found := found ++ ms.callbackArguments default 0 args.val kws.val
      | _ => pure ()
    | .stmt (.Assign _ ts v _) =>
      if ts.val.any (modelReceiverWrite l) && !isConstantDisplay v then found := #[(v, "")]
      found := found ++ ts.val.flatMap (modelWriteKeys l)
    | .stmt (.AnnAssign _ t _ v _) =>
      if let some v := v.val then
        if modelReceiverWrite l t && !isConstantDisplay v then found := #[(v, "")]
        found := found ++ modelWriteKeys l t
    | .stmt (.AugAssign _ t _ v) =>
      -- `x += v` writes `v` into `x` when `x` holds a value that the models give.
      let writes := match t with
        | .Name .. => modelReceiver l t
        | t => modelReceiverWrite l t
      if writes && !isConstantDisplay v then found := #[(v, "")]
      found := found ++ modelWriteKeys l t
    -- A `for` loop, a `with` statement and a comprehension write the values that they bind into
    -- their target, e.g. `f` into `c.a` in `for c.a in [f]`, so a target with an attribute or item
    -- store into a value that the models give is rejected, whatever the values.
    | .stmt (.For _ t _ _ _ _) | .stmt (.AsyncFor _ t _ _ _ _) =>
      if modelReceiverWrite l t then
        out := out.push (rej .modelCallbacks t.ann targetMessage)
    | .stmt (.With _ items _ _) | .stmt (.AsyncWith _ items _ _) =>
      for item in items.val do
        let .mk_withitem _ _ t := item
        if let some t := t.val then
          if modelReceiverWrite l t then
            out := out.push (rej .modelCallbacks t.ann targetMessage)
    | .expr (.ListComp _ _ gens) | .expr (.SetComp _ _ gens) | .expr (.DictComp _ _ _ gens)
    | .expr (.GeneratorExp _ _ gens) =>
      for g in gens.val do
        let .mk_comprehension _ t _ _ _ := g
        if modelReceiverWrite l t then
          out := out.push (rej .modelCallbacks t.ann targetMessage)
    | _ => pure ()
    for (v, param) in found do
      if callbackRanges.contains (key v.ann) then continue
      callbackRanges := callbackRanges.insert (key v.ann)
      out := out.push (rej .modelCallbacks v.ann (if callee.isEmpty then
        s!"a value that isn't a constant, written into a value that the PySpec models give, which the library may call"
        else s!"a value that isn't a constant, passed to the PySpec model callable {callee} at {param}, which takes it only in the forms that model-callbacks admits: the library may call it"))
  return out

end

end StrataPython.Admission
