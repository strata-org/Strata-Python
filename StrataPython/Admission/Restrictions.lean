/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Names
public import StrataPython.Admission.Classes
public import StrataPython.Admission.ModelResolve

/-! # The admission pass's rules from "PyHard input restrictions, v2"

The syntactic rules that docs/PyHardInputRestrictions.md adds to the pass, each named by its
restriction ID: where a class statement may appear (CGEN-2), which decorators a
function or a class may have (CGEN-5, CGEN-8), generators and coroutines (CGEN-6, CGEN-7), stubs
(CGEN-10), bindings (BIND-1 to BIND-3), class bodies (SHAPE-2), unfrozen dataclasses (EQHS-1),
comprehensions and generator expressions (CMPR-1, CMPR-4), slices and dict unpacking (COLL-1,
COLL-2), `match` (PATMAT-1), the names that annotations read (ANNO-1), type parameters (ANNO-2),
and constants (VALS-1). The rules for `super()` (SHAPE-8) and for starred targets (UNPK-1) are in
`Names.lean` and `Syntax.lean`.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange Ann)
open StrataPython (stmt expr arguments arg alias keyword comprehension)

public section

/-- Whether a function's body is a stub's: exactly `...`, optionally followed by an `if False:`
block without `else` or `elif` that states a contract. An `else` runs whenever the function is
called, so a body with one isn't a stub's. -/
def isStubBody (body : Array (stmt SourceRange)) : Bool :=
  match body.toList with
  | [.Expr _ (.Constant _ (.ConEllipsis _) _)] => true
  | [.Expr _ (.Constant _ (.ConEllipsis _) _), .If _ (.Constant _ (.ConFalse _) _) _ orelse] =>
    orelse.val.isEmpty
  | _ => false

/-- Whether a decorator is the name `n`. -/
def isNameDecorator (n : String) : expr SourceRange → Bool
  | .Name _ x _ => x.val == n
  | _ => false

/-- The keywords of `@dataclass(...)` that the pass admits with a literal value: those that the
pass models. `slots` and `weakref_slot` are admitted only as `False`: with `slots=True`,
`@dataclass` returns a new class, and `weakref_slot=True` needs `slots=True`. -/
def dataclassKnownKeywords : List String :=
  ["init", "repr", "eq", "order", "unsafe_hash", "frozen", "match_args", "kw_only", "slots",
   "weakref_slot"]

/-- Whether an expression is a literal `True` or `False`. -/
def isBoolLiteral : expr SourceRange → Bool
  | .Constant _ (.ConTrue _) _ | .Constant _ (.ConFalse _) _ => true
  | _ => false

/-- Whether a class whose MRO, after the class itself, is `bases` in one world of the class graph
has an attribute `n` that `getattr(cls, n)` finds there or on the metaclass `type`: a name that a
program class's body binds, an attribute of a class that the inventory lists
(`inventoryOwner?`), or any name of a class that the inventory doesn't describe, e.g.
`typing.Generic`. -/
def inheritedName (p : ProgramInfo) (bases : List String) (n : String) : Bool :=
  (inventoryOwner? "type" n).isSome || bases.any fun k => match p.classes.get? k with
    | some b => b.ownNames.contains n
    | none => k != "builtins.object" &&
        let t := (k.dropPrefix "builtins.").toString
        (!inventoryTypes.contains t || (inventoryOwner? t n).isSome)

/-- Whether an admitted builtin is a generic class, which an annotation subscripts with type
arguments. `none` for a name that the classification doesn't cover: a test pins that it covers
every admitted builtin, so that a newly admitted generic can't be missed. -/
def builtinGeneric? : String → Option Bool
  | "list" | "dict" | "set" | "frozenset" | "tuple" | "type" | "enumerate" | "ExceptionGroup"
  | "BaseExceptionGroup" => some true
  | "len" | "range" | "print" | "isinstance" | "next" | "iter" | "str" | "int" | "bool" | "float"
  | "complex" | "object" | "property" | "super" | "classmethod" | "staticmethod" | "zip" | "map"
  | "filter" | "reversed" | "sum" | "min" | "max" | "sorted" | "any" | "all" | "getattr"
  | "hasattr" | "setattr" | "delattr" | "id" => some false
  | n => if builtinExceptions.contains n then some false else none

/-- Whether an admitted member of `typing` is a generic, or a special form that needs arguments
(e.g. `Optional`), as `builtinGeneric?` says for builtins. -/
def typingGeneric? : String → Option Bool
  | "List" | "Dict" | "Set" | "Tuple" | "Optional" | "Union" | "Literal" | "Annotated"
  | "Required" | "NotRequired" => some true
  | "TypedDict" | "Any" | "Never" | "NoReturn" => some false
  | _ => none

/-- CPython 3.12's builtins that aren't classes: its functions and constants. -/
def builtinNonTypes : List String :=
  ["Ellipsis", "False", "None", "NotImplemented", "True", "__build_class__", "__debug__",
   "__doc__", "__import__", "__name__", "__package__", "__spec__", "abs", "aiter", "all", "anext",
   "any", "ascii", "bin", "breakpoint", "callable", "chr", "compile", "copyright", "credits",
   "delattr", "dir", "divmod", "eval", "exec", "exit", "format", "getattr", "globals", "hasattr",
   "hash", "help", "hex", "id", "input", "isinstance", "issubclass", "iter", "len", "license",
   "locals", "max", "min", "next", "oct", "open", "ord", "pow", "print", "quit", "repr", "round",
   "setattr", "sorted", "sum", "vars"]

/-- The builtins that `builtinGeneric?` knows and that aren't classes (`builtinNonTypes`): the
functions, which no annotation names. -/
def builtinFunctions : List String := builtinNonTypes.filter (builtinGeneric? · == some false)

/-! ## The stub's return type (CGEN-10)

A stub's return type is closed when everything that the returned value can hold has a type that
the pass follows to its end. The walk fails closed: a name that it doesn't follow makes the type
open. -/

/-- What a name or an attribute of a type expression denotes, as far as the stub rule follows
it. -/
inductive TypeTarget where
  /-- A member of `typing`. -/
  | typing (name : String)
  /-- A builtin that the module doesn't bind. -/
  | builtin (name : String)
  /-- A class statement of a program module's top level. -/
  | cls (module name : String)
  /-- A module-level alias of a program module whose value isn't a name or an attribute, as in
  `V = List[int]`. -/
  | alias (module : String) (value : expr SourceRange)
  /-- A module, by its dotted name. -/
  | module (path : String)
  /-- A name that a PySpec model module binds to a model class. -/
  | model (module name : String)
  /-- A name that a PySpec model module binds to a type alias. -/
  | modelAlias (module name : String)
  /-- A value that is no type, e.g. a function, and why the rule doesn't follow it. -/
  | notType (why : String)
  /-- A member of a module without a model, a member of a model module other than a model class,
  or a builtin that the pass doesn't admit, and why the rule doesn't follow it. -/
  | unmodelled (why : String)
  /-- Anything else that the rule doesn't follow, and why. -/
  | unfollowed (why : String)

/-- What the name (`.inl`) or the expression (`.inr`) read in the program module `m` denotes. It
follows aliases (`X = Y` and `X: T = Y`, bound once), the imports from program modules, and the
attributes of modules. Each step uses one unit of `fuel`; running out gives `unfollowed`. -/
def typeTarget (p : ProgramInfo) : Nat → String → String ⊕ expr SourceRange → TypeTarget
  | 0, _, _ => .unfollowed "a chain of aliases too long to follow"
  | fuel + 1, m, .inl n =>
    let scope := ((p.modules.get? m).map (·.scope)).getD {}
    match (scope.getD n #[]).toList with
    | [] =>
      let why := s!"{n}, which nothing binds"
      if (builtinGeneric? n).isSome then .builtin n
      else if builtinNonTypes.contains n then .notType s!"the builtin {n}, which isn't a class"
      else if allBuiltinsSet.contains n then .unmodelled why
      else .unfollowed why
    | [b] => match b.source with
      | .cls => .cls m n
      | .assign v => typeTarget p fuel m (.inr v)
      | .importMember "typing" x => .typing x
      | .importMember pm x =>
        if p.modules.contains s!"{pm}.{x}" then
          match p.imports.fromRead pm x with
          | .submodule => .module s!"{pm}.{x}"
          | .unknown => .unmodelled s!"{n}: {p.imports.unknownReason pm x}"
        else if p.modules.contains pm then typeTarget p fuel pm (.inl x)
        else if p.modelClasses.contains (pm, x) then .model pm x
        else if p.modelAliases.contains (pm, x) then .modelAlias pm x
        else if p.modelValues.contains (pm, x) then .notType s!"{n}, a PySpec model function or ghost"
        else .unmodelled s!"{n}, imported from {pm}"
      | .importModule path => .module path
      | .fn => .notType s!"{n}, which isn't a class or an alias"
      | .other => .unfollowed s!"{n}, which isn't a class or an alias"
    | _ => .unfollowed s!"{n}, which the module binds more than once"
  | fuel + 1, m, .inr e => match e with
    | .Name _ x _ => typeTarget p fuel m (.inl x.val)
    | .Attribute _ v a _ => match typeTarget p fuel m (.inr v) with
      | .module "typing" => .typing a.val
      | .module q =>
        if p.modules.contains s!"{q}.{a.val}" then
          match p.imports.read m e.ann.start.byteIdx q a.val with
          | .submodule => .module s!"{q}.{a.val}"
          | .unknown => .unmodelled s!"{q}.{a.val}: {p.imports.unknownReason q a.val}"
        else if p.modules.contains q then typeTarget p fuel q (.inl a.val)
        -- A model submodule, as for a program module. A package without a model may bind `a`, but
        -- `unmodelled-member` rejects that read already, so the stub rule follows the submodule.
        else if p.modelModules.contains s!"{q}.{a.val}" then
          let read := if p.modelModules.contains q then p.imports.read m e.ann.start.byteIdx q a.val
            else .submodule
          match read with
          | .submodule => .module s!"{q}.{a.val}"
          | .unknown => .unmodelled s!"{q}.{a.val}: {p.imports.unknownReason q a.val}"
        else if p.modelClasses.contains (q, a.val) then .model q a.val
        else if p.modelAliases.contains (q, a.val) then .modelAlias q a.val
        else if p.modelValues.contains (q, a.val) then .notType s!"{q}.{a.val}, a PySpec model function or ghost"
        else .unmodelled s!"{q}.{a.val}"
      | _ => .unfollowed s!"the attribute {a.val} of something other than a module"
    | e => .alias m e

/-- The class statement `k` of the top level of the program module `m`, the first one if two
bind `k`. -/
def classStmt? (p : ProgramInfo) (m k : String) : Option (stmt SourceRange) :=
  (p.modules.get? m).bind (·.classStmts.get? k)

/-- Whether a class statement declares a generic: with PEP 695 type parameters, or with a base
that subscripts `Generic`. -/
def isUserGeneric : stmt SourceRange → Bool
  | .ClassDef _ _ bases _ _ _ tps =>
    !tps.val.isEmpty || bases.val.any fun
      | .Subscript _ (.Name _ g _) _ _ | .Subscript _ (.Attribute _ _ g _) _ _ => g.val == "Generic"
      | _ => false
  | _ => false

/-- Why a part of a stub's return type is open. -/
inductive OpenReason where
  | any
  | object
  | bareGeneric
  | unfollowed (why : String)
  /-- A model class whose instances may hold a value of a type that the rule doesn't follow
  (`modelClassTable`), with why. -/
  | openModelClass (why : String)
  /-- A field that a method writes, with no annotation in the class or its bases. -/
  | unannotatedField (field : String)
  /-- A string that isn't a name that the rule follows. -/
  | forwardReference (text : String)

/-- An open part of a stub's return type, with the module and the range where it is, and the
class whose field or base it is in, if any. -/
structure OpenPart where
  reason : OpenReason
  module : String
  range : SourceRange
  cls : Option String := none

/-- A type expression to check: in the module `module`, and in a field or a base of `cls`. -/
structure TypeItem where
  module : String
  e : expr SourceRange
  cls : Option String := none

/-- The first parameter of a method, which receives the instance: none for a static method or
a class method. -/
def methodSelf? (args : arguments SourceRange) (decos : Array (expr SourceRange)) :
    Option String :=
  if decos.any (fun d => isNameDecorator "staticmethod" d || isNameDecorator "classmethod" d) then
    none
  else
    let .mk_arguments _ posOnly pos .. := args
    match ((posOnly.val ++ pos.val)[0]? : Option (StrataPython.arg SourceRange)) with
    | some (.mk_arg _ self _ _) => some self.val
    | none => none

/-- The attribute stores of the methods of the body of class `cls`, nested functions included.
Each store is given with its attribute, mangled in `cls` as CPython mangles it (`self.__x` in
class `C` stores `_C__x`), its range, and whether it stores a field of the instance: its
receiver is the method's first parameter, outside nested scopes, in a method that never rebinds
that parameter. A store `self.y: T = v` comes with its annotation `T`. -/
def methodStores (cls : String) (body : Array (stmt SourceRange)) :
    Array (String × SourceRange × Bool × Option (expr SourceRange)) :=
  body.flatMap fun
    | .FunctionDef _ _ args fb decos .. | .AsyncFunctionDef _ _ args fb decos .. =>
      let ns := nodes fb.val
      let inner := outermost (ns.filterMap innerScope?)
      let self? := (methodSelf? args decos.val).filter fun self => !ns.any fun
        | .expr (.Name r v ctx) => isWrite ctx && v.val == self && !withinAny inner r
        | _ => false
      let isSelf (v : expr SourceRange) (r : SourceRange) : Bool := match v, self? with
        | .Name _ x _, some self => x.val == self && !withinAny inner r
        | _, _ => false
      let annotated : Std.HashMap (Nat × Nat) (expr SourceRange) := ns.foldl (fun mp n => match n with
        | .stmt (.AnnAssign _ t a ..) => mp.insert (t.ann.start.byteIdx, t.ann.stop.byteIdx) a
        | _ => mp) {}
      ns.filterMap fun
        | .expr (.Attribute r v a ctx) =>
          if isWrite ctx then
            some (mangle cls a.val, r, isSelf v r, annotated.get? (r.start.byteIdx, r.stop.byteIdx))
          else none
        | _ => none
    | _ => #[]

/-- The fields of the class `k` of module `m` and of the program classes among its bases,
transitively, that have an annotation: in the class body, or in a method, `self.y: T = v`. Each is
mangled in its own class, so that `self.__x` of `C` and of a subclass `D` are the two fields
`_C__x` and `_D__x`, as in CPython. A worklist takes each class once, also in a diamond of bases,
so its steps are at most the program's classes and one. -/
def annotatedFields (p : ProgramInfo) (m k : String) : Std.HashSet String := Id.run do
  let fuel := p.modules.fold (fun n _ mi => n + mi.nodes.size) 2
  let mut out : Std.HashSet String := {}
  let mut seen : Std.HashSet (String × String) := {(m, k)}
  let mut work : Array (String × String) := #[(m, k)]
  for _ in [0:p.classes.size + 1] do
    let some (cm, ck) := work.back? | break
    work := work.pop
    if let some (.ClassDef _ _ bases _ body _ _) := classStmt? p cm ck then
      for st in body.val do
        if let .AnnAssign _ (.Name _ x _) .. := st then out := out.insert (mangle ck x.val)
      for (x, _, isSelf, a?) in methodStores ck body.val do
        if isSelf && a?.isSome then out := out.insert x
      for b in bases.val do
        if let .cls bm bk := typeTarget p fuel cm (.inr b) then
          if !seen.contains (bm, bk) then
            seen := seen.insert (bm, bk)
            work := work.push (bm, bk)
  return out

/-- The ranges of the calls of `setattr` with a computed name in the methods of the class body
`body`, nested functions included: each may store any attribute. -/
def computedStores (body : Array (stmt SourceRange)) : Array SourceRange :=
  body.flatMap fun
    | .FunctionDef _ _ _ fb .. | .AsyncFunctionDef _ _ _ fb .. => (nodes fb.val).filterMap fun
      | .expr e@(.Call r ..) => match attrCall? e with
        | some { kind := .write, name := none, .. } => some r
        | _ => none
      | _ => none
    | _ => #[]

/-- The open attribute stores of the methods of class statement `cs` (in module `m`): a store
of an instance field with no annotation in the class or its bases, every store through
another receiver (another name for `self`, a nested function's parameter, a static or class
method), which may store anything anywhere, and every store by a computed name. -/
def openStores (p : ProgramInfo) (m : String) (cs : stmt SourceRange) :
    Array (OpenReason × SourceRange) :=
  match cs with
  | .ClassDef _ k _ _ body _ _ =>
    let stores := methodStores k.val body.val
    -- Only a store of an instance field reads the fields that the class and its bases annotate.
    let annotated := if stores.any (·.2.2.1) then annotatedFields p m k.val else {}
    stores.filterMap (fun (x, r, isSelf, _) =>
      if !isSelf then some (.unfollowed s!"the attribute store of {x} through something other than the method's instance parameter", r)
      else if annotated.contains x then none
      else some (.unannotatedField x, r)) ++
    (computedStores body.val).map (.unfollowed "an attribute store by setattr with a computed name", ·)
  | _ => #[]

/-- The work that a class adds: its bases other than `object`, and its field annotations, each
read in its module; and its fields without an annotation. -/
def classWork (p : ProgramInfo) (m : String) (cs : stmt SourceRange) :
    Array TypeItem × Array OpenPart :=
  match cs with
  | .ClassDef _ k bases _ body _ _ =>
    let bs := bases.val.filter fun b => match typeTarget p 2 m (.inr b) with
      | .builtin "object" => false
      | _ => true
    let fields := body.val.filterMap (fun
      | .AnnAssign _ (.Name ..) a .. => some a
      | _ => none) ++
      (methodStores k.val body.val).filterMap fun (_, _, isSelf, a?) => if isSelf then a? else none
    ((bs ++ fields).map fun e => { module := m, e, cls := some k.val },
     (openStores p m cs).map fun (reason, r) =>
       { reason, module := m, range := r, cls := some k.val })
  | _ => (#[], #[])

/-- The builtins whose instances hold values of any type: `property`, `super`, `classmethod` and
`staticmethod` objects, and the lazy builtins' iterators, which hold their sources, whatever the
type arguments of `enumerate[...]` say. The exception classes (`builtinExceptions`) are such too:
their `args` hold anything. -/
def openBuiltins : List String :=
  ["property", "super", "classmethod", "staticmethod", "zip", "enumerate", "map", "filter",
   "reversed"]

/-- The lazy types, by full name: iterators, generators, iterables, dict views, awaitables and
coroutines, also the asynchronous iterators and generators. A value of such a type gives its
elements later, so the trusted assumption `model-element-types` doesn't cover them, and a model
type that may hold one is open. -/
def lazyTypes : List String :=
  (["Iterator", "Iterable", "Generator", "AsyncIterator", "AsyncIterable", "AsyncGenerator",
    "Awaitable", "Coroutine", "KeysView", "ValuesView", "ItemsView", "MappingView"].flatMap
    fun n => [s!"typing.{n}", s!"collections.abc.{n}"]) ++
  ["builtins.dict_keys", "builtins.dict_values", "builtins.dict_items"]

/-- Whether an argument of `Literal[...]` is a value that it admits: a `str`, `int`, `bool` or
`None` constant, or a negative `int`. -/
def isLiteralValue : expr SourceRange → Bool
  | .Constant _ (.ConString ..) _ | .Constant _ (.ConPos ..) _ | .Constant _ (.ConNeg ..) _
  | .Constant _ (.ConTrue _) _ | .Constant _ (.ConFalse _) _ | .Constant _ (.ConNone _) _ => true
  | .UnaryOp _ (.USub _) (.Constant _ (.ConPos ..) _) => true
  | _ => false

/-- The type arguments to check: for a tuple (`isTuple`) with at least two arguments, the last
one may be `...`, which is then no type. -/
def tupleArgs (isTuple : Bool) (args : Array (expr SourceRange)) : Array (expr SourceRange) :=
  match args.back? with
  | some (.Constant _ (.ConEllipsis _) _) => if isTuple && args.size ≥ 2 then args.pop else args
  | _ => args

/-- What a PySpec type refers to, for the stub rule: why it is open, or a name that the model
table resolves. -/
inductive ModelTypeRef where
  | opens (why : String)
  | named (id : PythonIdent)

/-- The references of the PySpec type `ty`, found at `place`, e.g. "the field v of lib.A". `None`,
a literal and a builtin scalar refer to nothing, and a generic refers to its arguments. A TypedDict
refers to the types of its declared keys' values. Both rest on the trusted assumption
`model-element-types` (see `Rule.modelContract`). `Any`, `object`, a lazy type
(`lazyTypes`), a generic without type arguments, a builtin whose instances hold any value, and a
type with no member at all are open. A name that the model table doesn't declare as a class or a
type alias, such as a type variable, is a `named` reference that the table doesn't resolve, so
the callers count it as open too. -/
def modelTypeRefs (place : String) (ty : Specs.SpecType) : Array ModelTypeRef :=
  (ty.idents.attach.flatMap fun ⟨si, _⟩ =>
    let id := si.name
    let mod := toString id.pythonModule
    let generic? := if mod == "builtins" then builtinGeneric? id.name
      else if mod == "typing" then typingGeneric? id.name else none
    if toString id == "_types.NoneType" then #[]
    else if mod == "typing" && id.name == "Any" then #[.opens s!"{place} is Any"]
    else if lazyTypes.contains (toString id) then
      #[.opens s!"{place} is {id}, a lazy type, which gives its elements later"]
    -- A class object reaches code where the rules don't see which class it is.
    else if toString id == "builtins.type" || toString id == "typing.Type" then
      #[.opens s!"{place} is a class object, {id}[...]"]
    else if toString id == "builtins.object" then #[.opens s!"{place} is object"]
    else if mod == "builtins" && openBuiltins.contains id.name then
      #[.opens s!"{place} is {id}, whose instances hold values of any type"]
    else if generic? == some true then
      if si.args.isEmpty then #[.opens s!"{place} is a generic without type arguments"]
      else si.args.attach.flatMap fun ⟨a, _⟩ => modelTypeRefs place a
    else if mod == "builtins" && generic? == some false && !openBuiltins.contains id.name &&
        !builtinExceptions.contains id.name && !builtinFunctions.contains id.name then #[]
    else #[.named id]) ++
  (ty.typedDicts.attach.flatMap fun ⟨td, _⟩ =>
    td.fieldTypes.attach.zipIdx.flatMap fun (⟨t, _⟩, i) =>
      modelTypeRefs s!"{(place.dropEndWhile (· == ',')).toString}, at the key {td.fields[i]?.getD ""}," t) ++
  (if ty.size == 0 then #[.opens s!"{place} is missing"] else #[])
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

/-- The node of the model table `t` that the name `name` of module `m` names: a class by its full
name (`.inl`), or a type alias by `module.name` (`.inr`). It follows imports through at most
`fuel` modules. -/
def modelNodeAt (t : Model.Table) (m name : String) : Nat → Option (String ⊕ String)
  | 0 => none
  | fuel + 1 =>
    match t.find? m name with
    | some (.imported src) => modelNodeAt t (toString src.pythonModule) src.name fuel
    | some (.cls c) => some (.inl c.fullName)
    | some (.alias _) => some (.inr s!"{m}.{name}")
    | some _ => none
    | none => (t.nestedIndex[s!"{m}.{name}"]?).map (.inl ·.fullName)

/-- The node of the model table `t` that `id` names, as `modelNodeAt` says. -/
def modelNode (t : Model.Table) (id : PythonIdent) (fuel : Nat) : Option (String ⊕ String) :=
  modelNodeAt t (toString id.pythonModule) id.name fuel

/-- The definition of the type alias `key` (`module.name`) of the model table `t`, if there is one. -/
def modelAliasDef? (t : Model.Table) (key : String) : Option Specs.SpecType :=
  t.modules.findSome? fun (m, es) => es.findSome? fun
    | (n, .alias d) => if s!"{m}.{n}" == key then some d else none
    | _ => none

/-- How many type aliases the IR follows from a type before it stops, as the PySpec lowering's
`typeAtoms` (`StrataPython/Dyn/PySpec/Check.lean`) does: past that many, it states nothing. -/
def irAliasFuel : Nat := 16

/-- Whether resolving the PySpec type `ty` follows more than `fuel` type aliases of the model table
`t`, through the aliases that stand for the whole type or for one of its alternatives, e.g.
`A | int` with `A = B` follows two. A cycle of aliases, e.g. `A = B` and `B = A`, never ends,
so it follows more than any `fuel`. -/
def aliasesBeyond (t : Model.Table) : Nat → Specs.SpecType → Bool
  | fuel, ty => ty.idents.any fun si =>
    match modelNode t si.name (t.index.size + 1) with
    | some (.inr key) => match fuel with
      | 0 => true
      | fuel + 1 => (modelAliasDef? t key).any (aliasesBeyond t fuel)
    | _ => false

/-- Whether the PySpec type `ty` is `None` alone once its aliases are resolved, e.g. `None`,
`Optional[None]`, `None | None` or a type alias `N = None`. The IR states nothing about the value
that a model function or method with that return type gives: the PySpec lowering's
`returnTypeTest` (`StrataPython/Dyn/PySpec/Check.lean`) gives no test for it, as for `Any`, so
the contract has no return clause, and the value is of no type that the pass follows. `fuel` bounds the
types visited, `ty` and the aliases and arguments it leads to; running out, e.g. on a cycle of
aliases, counts as `None` alone, which fails closed. -/
def isNoneOnly (t : Model.Table) : Nat → Specs.SpecType → Bool
  | 0, _ => true
  | fuel + 1, ty =>
    ty.size > 0 && ty.intLits.isEmpty && ty.stringLits.isEmpty && ty.typedDicts.isEmpty &&
      ty.idents.attach.all fun ⟨si, _⟩ =>
        let name := toString si.name
        name == "_types.NoneType" ||
        ((name == "typing.Optional" || name == "typing.Union") && !si.args.isEmpty &&
          si.args.attach.all fun ⟨a, _⟩ => isNoneOnly t fuel a) ||
        match modelNode t si.name (t.index.size + 1) with
        | some (.inr key) => (modelAliasDef? t key).any (isNoneOnly t fuel)
        | _ => false

/-- What the IR's return test reads of a return type's atoms: whether one of them is `Any`,
whether one has no test (and which), and whether one is a class, a string or an int. It mirrors
`typeAtoms` and `identTest` in `StrataPython/Dyn/PySpec/Check.lean`, and also names the atom
without a test; `StrataPythonTest/Admission/ModelMirrorTest.lean` checks that the two agree. -/
structure IrAtoms where
  any : Bool := false
  untestable : Option String := none
  tested : Bool := false

/-- Both `a` and `b`, as `typeAtoms` joins the atoms of a union. -/
def IrAtoms.join (a b : IrAtoms) : IrAtoms :=
  { any := a.any || b.any, untestable := a.untestable <|> b.untestable, tested := a.tested || b.tested }

/-- The modules whose names PySpec resolves without a model (`preludeModules` in
`StrataPython/Dyn/PySpec/Resolve.lean`). -/
def irPreludeModules : List String := ["builtins", "typing", "_types", "re"]

/-- The classes that `identTest` tests, by full name. -/
def irTestedNames : List String :=
  ["builtins.int", "builtins.float", "builtins.complex", "builtins.bytes", "builtins.str",
   "builtins.bool", "builtins.bytearray", "builtins.dict", "builtins.Exception", "typing.List",
   "typing.Dict", "typing.Sequence", "typing.Mapping", "typing.MutableSequence",
   "typing.MutableMapping", "typing.Generator"]

/-- What the IR's return test reads of the atom `id`, as `identTest`: `Any`, `None`, a class of
`irTestedNames` or a model class, or else no test. -/
def irIdentTest (t : Model.Table) (id : PythonIdent) : IrAtoms :=
  let s := toString id
  if s == "typing.Any" then { any := true }
  else if s == "_types.NoneType" then {}
  else if irTestedNames.contains s then { tested := true }
  else if irPreludeModules.contains (toString id.pythonModule) then { untestable := some s }
  else match modelNode t id (t.index.size + 1) with
    | some (.inl _) => { tested := true }
    | _ => { untestable := some s }

/-- What the IR's return test reads of `ty`, as `typeAtoms`: each atom, following at most `fuel`
type aliases. A literal is a string or an int, and a TypedDict a dict. -/
def irTypeAtoms (t : Model.Table) : Nat → Specs.SpecType → IrAtoms
  | fuel, ty =>
    let lits : IrAtoms := { tested := !ty.intLits.isEmpty || !ty.stringLits.isEmpty ||
      !ty.typedDicts.isEmpty }
    ty.idents.foldl (init := lits) fun acc si =>
      acc.join <| match fuel, modelNode t si.name (t.index.size + 1) with
        | fuel + 1, some (.inr key) => match modelAliasDef? t key with
          | some d => irTypeAtoms t fuel d
          | none => irIdentTest t si.name
        | _, _ => irIdentTest t si.name

/-- Why the IR states nothing about the value that a model function or method with the return
type `ty` gives, found at `place`, or `none` when it states its type. The IR's `returnTypeTest`
gives no test when an atom is `Any`, when an atom has no test (a standard-library name that it
doesn't list, a name that is no model class, or an alias past `irAliasFuel` of them), or when no
atom is a class, a string or an int, e.g. `None` alone. -/
def irReturnOpen (t : Model.Table) (place : String) (ty : Specs.SpecType) : Option String :=
  let a := irTypeAtoms t irAliasFuel ty
  if a.any then some s!"{place} is Any, about which the IR states nothing"
  else if let some n := a.untestable then
    some s!"{place} has the atom {n}, which the IR has no test for, so it states nothing about the value"
  else if !a.tested then some s!"{place} is None, about which the IR states nothing"
  else none

/-- How deep the IR states a field's type: `typeFact` records the type arguments nested deeper
than this as `{expr = "Type"}`. -/
def irFactFuel : Nat := 16

/-- Why the IR's record of the declared type `ty` of a model field, found at `place`, stops short,
or `none` when it doesn't. The IR records a field's type as a trusted fact, by `typeFact`, and
records the type arguments nested deeper than `fuel` levels as `{expr = "Type"}`. Such a field is
open: a conservative choice, which soundness doesn't need, since the trusted assumption
`model-element-types` covers those levels. A field's value needs nothing else from the IR: `typeFact`
records a TypedDict as `{expr = "TypedDict"}`, which states nothing, so a TypedDict field rests on
that assumption alone. This mirrors `typeFact` in `StrataPython/Dyn/PySpec/Module.lean`;
`StrataPythonTest/Admission/ModelMirrorTest.lean` checks that the two agree. -/
def irFieldOpen (place : String) : Nat → Specs.SpecType → Option String
  | 0, _ => some s!"{place} nests type arguments deeper than the {irFactFuel} levels that the IR states"
  | fuel + 1, ty =>
    ty.idents.attach.findSome? fun ⟨si, _⟩ =>
      si.args.attach.findSome? fun ⟨a, _⟩ => irFieldOpen place fuel a

/-- Why each class and each type alias of the PySpec model table `t` is open for the stub rule, by
the class's full name or the alias's `module.name`: `some why` when an instance of the class may hold a value of a type that the rule doesn't
follow, `none` when it can't. The values that an instance holds are those of the fields that the
class and its model bases declare, the values that its methods return, the classes that its class
variables and nested classes name, and those of its model subclasses, since a value of the class
may be an instance of one. A subclass that the library has and the model doesn't declare holds what
the class holds, by the trusted assumption `faithful-models`: it adds no member and keeps the
declared type and contract of every member that it overrides (`Rule.modelContract`). A base
other than `object` or a model class, a class variable bound to something other than a model
class, and a name that the table doesn't declare as a class or an alias make the class open.

The table is a graph whose nodes are the classes and the type aliases: each node has its own
reason to be open, if any, and the nodes that it reaches. A node is open when it reaches an open
node, so one walk backwards from the open nodes decides every node. Each node enters the walk at
most once, so the number of nodes plus one rounds, the default of `rounds?`, suffice; if the
walk doesn't finish within `rounds?` rounds, every node is open. -/
def modelOpenness (t : Model.Table) (rounds? : Option Nat := none) :
    Std.HashMap String (Option String) := Id.run do
  let fuel := t.index.size + 1
  let classes : Array Model.ModelClass :=
    (t.modules.flatMap fun (_, es) => es.filterMap fun | (_, .cls c) => some c | _ => none) ++
      t.nested.map (·.2)
  let aliases : Array (String × Specs.SpecType) :=
    t.modules.flatMap fun (m, es) => es.filterMap fun | (n, .alias d) => some (s!"{m}.{n}", d) | _ => none
  let key : String ⊕ String → String := fun | .inl k | .inr k => k
  -- Each node's own reason, and the nodes that it reaches.
  let mut own : Std.HashMap String String := {}
  let mut reaches : Std.HashMap String (Array String) := {}
  let mut nodes : Array String := #[]
  let refsOf (place : String) (ty : Specs.SpecType) : Option String × Array String :=
    (modelTypeRefs place ty).foldl (fun (why, out) r => match r with
      | .opens w => (why <|> some w, out)
      | .named id => match modelNode t id fuel with
        | some n => (why, out.push (key n))
        | none => (why <|> some s!"{place} is {id}, which the stub rule doesn't follow", out)) (none, #[])
  for c in classes do
    let k := c.fullName
    nodes := nodes.push k
    let mut why : Option String := none
    let mut out : Array String := #[]
    for f in c.decl.fields do
      let (w, o) := refsOf s!"the field {f.name} of {k}" f.type
      why := why <|> w <|> irFieldOpen s!"the field {f.name} of {k}" irFactFuel f.type
      out := out ++ o
    for b in c.decl.bases do
      match modelNode t b fuel with
      | some (.inl bk) =>
        out := out.push bk
        reaches := reaches.alter bk (·.getD #[] |>.push k)
      | _ => if toString b != "builtins.object" then why := why <|> some s!"{k} has the base {b}"
    for v in c.decl.classVars do
      let node := if v.value.contains '.' then
          (PythonIdent.ofString v.value).bind (modelNode t · fuel)
        else modelNodeAt t c.module v.value fuel
      match node with
      | some (.inl vk) => out := out.push vk
      | _ => why := why <|> some s!"the class variable {v.name} of {k} is {v.value}, which isn't a model class"
    for s in c.decl.subclasses do
      out := out.push s!"{k}.{s.name}"
    -- A method gives the value it returns; `__init__` gives none. The IR may state nothing about
    -- that value, e.g. for `None` (`irReturnOpen`).
    for f in c.decl.methods do
      if f.name != "__init__" then
        let (w, o) := refsOf s!"the return type of {k}.{f.name}" f.returnType
        why := why <|> w
        out := out ++ o
        why := why <|> irReturnOpen t s!"the return type of {k}.{f.name}" f.returnType
    if let some w := why then own := own.insert k w
    reaches := reaches.alter k (·.getD #[] ++ out)
  for (k, d) in aliases do
    nodes := nodes.push k
    let (w, o) := refsOf s!"the type alias {k}" d
    -- The IR follows `irAliasFuel` aliases, `k` included, and states nothing past them.
    let w := w <|> if aliasesBeyond t (irAliasFuel - 1) d then
        some s!"the type alias {k} leads through more than {irAliasFuel} type aliases, e.g. by a cycle of aliases, and the IR follows only {irAliasFuel}"
      else none
    if let some w := w then own := own.insert k w
    reaches := reaches.alter k (·.getD #[] ++ o)
  -- Walk backwards from the open nodes. A node enters `work` when it becomes open.
  let mut reachedBy : Std.HashMap String (Array String) := {}
  for (u, vs) in reaches.toList do
    for v in vs do
      reachedBy := reachedBy.alter v (·.getD #[] |>.push u)
  let mut why : Std.HashMap String String := own
  let mut work : Array String := own.toArray.map (·.1)
  for _ in [0:rounds?.getD (nodes.size + 1)] do
    let some v := work.back? | break
    work := work.pop
    let w := why.getD v ""
    for u in reachedBy.getD v #[] do
      if !why.contains u then
        why := why.insert u w
        work := work.push u
  if !work.isEmpty then
    return nodes.foldl (fun acc k => acc.insert k (some (why.getD k "the walk of the model table didn't finish"))) {}
  return nodes.foldl (fun acc k => acc.insert k why[k]?) {}

/-- The dotted name of an attribute chain, e.g. `a.b.c`; `…` for any other expression. -/
@[expose] def chainText : expr SourceRange → String
  | .Name _ x _ => x.val
  | .Attribute _ v y _ => s!"{chainText v}.{y.val}"
  | _ => "…"

/-- The attribute chain of the names `first :: rest`, e.g. `a.b.c`, each part with the range `r`. -/
@[expose] def chainOf (r : SourceRange) : List String → Option (expr SourceRange)
  | [] => none
  | first :: rest =>
    some (rest.foldl (fun acc y => .Attribute r acc ⟨r, y⟩ (.Load r)) (.Name r ⟨r, first⟩ (.Load r)))

/-- The attribute chain that the string `s`, found at `r`, spells, if `s` is a dotted name, e.g.
`"lib.C"`. Each part of the chain has the string's range. -/
@[expose] def stringChain? (r : SourceRange) (s : String) : Option (expr SourceRange) :=
  if !isDottedName s then none
  else chainOf r ((s.toList.splitOn '.').map String.ofList)

/-- Where a PySpec type stands: as the type of the value that a call returns, or as the type of
a field. -/
inductive TypePosition where
  | returned
  | field
  deriving BEq

/-- Why the PySpec type `ty` of a value that a model gives the program, found at `place`, is open,
given the openness of the table's classes and aliases (`modelOpenness`), or `none` when it is
closed. Below the top level, a value that a call returns and a field's value are decided the
same way: the type is open when something that it can hold is open (`modelTypeRefs`), and the
element types of a generic and the values of a TypedDict's declared keys count by the trusted
assumption `model-element-types` (`Rule.modelContract`), which the IR doesn't state. At the top
level, the two positions differ. A returned value needs a test in the IR's return clause
(`irReturnOpen`), so `None` alone, `Any` and an atom without a test are open. A field's value
rests on the trust alone, e.g. a TypedDict field, whose IR record states nothing; only a field
whose type nests type arguments deeper than 16 levels is open, conservatively (`irFieldOpen`). -/
def modelTypeOpen (t : Model.Table) (openness : Std.HashMap String (Option String)) (place : String)
    (position : TypePosition) (ty : Specs.SpecType) : Option String :=
  ((modelTypeRefs place ty).findSome? fun
    | .opens w => some w
    | .named id => match modelNode t id (t.index.size + 1) with
      | some (.inl k) | some (.inr k) => openness.getD k none
      | none => some s!"{place} is {id}, which the stub rule doesn't follow") <|>
  if position == .returned then irReturnOpen t place ty else irFieldOpen place irFactFuel ty

/-- The entry of the model table `t` that the name `name` of module `m` stands for, following imports
through at most `fuel` modules. -/
def modelEntryAt (t : Model.Table) (m name : String) : Nat → Option Model.Entry
  | 0 => none
  | fuel + 1 =>
    match t.find? m name with
    | some (.imported src) => modelEntryAt t (toString src.pythonModule) src.name fuel
    | e => e

/-- The names of the model table `t` that stand for a type alias, and those that stand for a function
or a ghost, as `(module, name)`. -/
def modelMemberKinds (t : Model.Table) : Std.HashSet (String × String) × Std.HashSet (String × String) :=
  t.modules.foldl (fun acc (m, es) => es.foldl (fun (as, vs) (n, _) =>
    match modelEntryAt t m n (t.index.size + 1) with
    | some (.alias _) => (as.insert (m, n), vs)
    | some (.func ..) | some (.ghost _) => (as, vs.insert (m, n))
    | _ => (as, vs)) acc) ({}, {})

/-- The names of the model table `t` that stand for a model class, as `(module, name)`, each with
why the class is open for the stub rule, as `openness` (`modelOpenness t`) says, or `none`. -/
def modelClassTable (t : Model.Table) (openness : Std.HashMap String (Option String)) :
    Std.HashMap (String × String) (Option String) :=
  t.modules.foldl (fun acc (m, es) => es.foldl (fun acc (n, _) =>
    match modelNodeAt t m n (t.index.size + 1) with
    | some (.inl k) => acc.insert (m, n) ((openness.getD k none).map (s!"the model class {k}, because {·}"))
    | _ => acc) acc) {}

/-- The class `k` of module `m` and the program classes that derive from it, directly or not, that
`seen` doesn't hold, each once, as `(module, name)`, with `seen` updated, and whether the walk
visited them all within `rounds?` rounds. Each class is visited once, so `p.classes.size + 1`
rounds, the default, suffice. The walk doesn't enter a class that `seen` holds: a caller that
adds each class only with its subclasses (`openParts`) has them in `seen` already. So the walks of
one caller take each class once. -/
def unseenSubclasses (p : ProgramInfo) (seen : Std.HashSet (String × String)) (m k : String)
    (rounds? : Option Nat := none) :
    Array (String × String) × Std.HashSet (String × String) × Bool := Id.run do
  if seen.contains (m, k) then return (#[], seen, true)
  let mut seen := seen.insert (m, k)
  let mut out : Array (String × String) := #[(m, k)]
  let mut work : Array (String × String) := #[(m, k)]
  for _ in [0:rounds?.getD (p.classes.size + 1)] do
    let some (cm, ck) := work.back? | break
    work := work.pop
    for sub in p.subclasses.getD s!"{cm}:{ck}" #[] do
      if !seen.contains sub then
        seen := seen.insert sub
        out := out.push sub
        work := work.push sub
  return (out, seen, work.isEmpty)

/-- The open parts of the annotation `a` of a stub in the program module `m`. With `deep`, the
walk also enters the classes it reaches and their subclasses: their bases and fields. A string in
a field annotation that is a plain name, as in `next: Optional["Node"]`, is followed as that name.
Each type expression and each class is visited once, so a recursive class ends, and the work is
linear in the classes that the walk reaches. -/
def openParts (p : ProgramInfo) (m : String) (a : expr SourceRange) (deep : Bool := true)
    (limit? : Option Nat := none) : Array OpenPart := Id.run do
  let totalNames := p.modules.fold (fun s _ mi => s + mi.scope.size) 0
  -- Each expression is processed once, and pushes at most its children, one alias value, or a
  -- class's bases and fields once: the work is at most about three items per node.
  let limit := limit?.getD (4 * (p.modules.fold (fun s _ mi => s + mi.nodes.size) 0 +
    (walkExpr #[] a).size) + 4)
  let mut out : Array OpenPart := #[]
  let mut work : Array TypeItem := #[{ module := m, e := a }]
  let mut seen : Std.HashSet (String × Nat × Nat) := {}
  let mut seenClasses : Std.HashSet (String × String) := {}
  for _ in [0:limit] do
    let some it := work.back? | break
    work := work.pop
    let key := (it.module, it.e.ann.start.byteIdx, it.e.ann.stop.byteIdx)
    if seen.contains key then continue
    seen := seen.insert key
    let part (reason : OpenReason) : OpenPart :=
      { reason, module := it.module, range := it.e.ann, cls := it.cls }
    let item (e : expr SourceRange) : TypeItem := { module := it.module, e, cls := it.cls }
    -- An alias takes two steps (its name, then its value), and so does each attribute.
    let fuel := 2 * (totalNames + (walkExpr #[] it.e).size) + 2
    -- A name, an attribute, or a string that names one.
    let named : Option TypeTarget := match it.e with
      | .Name .. | .Attribute .. => some (typeTarget p fuel it.module (.inr it.e))
      | .Constant _ (.ConString _ t) _ =>
        if it.cls.isSome && isIdentifier t.val && t.val != "Any" && t.val != "object" then
          some (typeTarget p fuel it.module (.inl t.val))
        else none
      | _ => none
    match named with
    | some t =>
      match t with
      | .typing "Any" => out := out.push (part .any)
      -- A bare `TypedDict` holds any dict.
      | .typing "TypedDict" => out := out.push (part (.unfollowed "a bare typing.TypedDict"))
      | .typing x =>
        match typingGeneric? x with
        | some true => out := out.push (part .bareGeneric)
        | some false => pure ()
        | none => out := out.push (part (.unfollowed s!"typing.{x}"))
      | .builtin "object" => out := out.push (part .object)
      | .builtin x =>
        if builtinGeneric? x == some true then out := out.push (part .bareGeneric)
        else if builtinFunctions.contains x then out := out.push (part (.unfollowed s!"the function {x}"))
        else if openBuiltins.contains x || builtinExceptions.contains x then
          out := out.push (part (.unfollowed s!"{x}, whose instances hold values of any type"))
      | .cls cm k =>
        match classStmt? p cm k with
        | none => out := out.push (part (.unfollowed s!"the class {k}, which isn't at its module's top level"))
        | some cs =>
          if isUserGeneric cs then out := out.push (part .bareGeneric)
          else if deep then
            -- A value of class `k` may be an instance of any subclass of `k`.
            let (subs, seen', all) := unseenSubclasses p seenClasses cm k
            seenClasses := seen'
            if !all then
              out := out.push (part (.unfollowed s!"the subclasses of the class {k}, which the rule couldn't all visit"))
            for (sm, sk) in subs do
              if let some scs := classStmt? p sm sk then
                let (items, opens) := classWork p sm scs
                work := work ++ items
                out := out ++ opens
      | .alias am v => work := work.push { module := am, e := v, cls := it.cls }
      | .module q => out := out.push (part (.unfollowed s!"the module {q}"))
      | .model q k =>
        if deep then
          if let some (some why) := p.modelClasses[(q, k)]? then out := out.push (part (.openModelClass why))
      | .modelAlias q k => out := out.push (part (.unfollowed s!"{q}.{k}"))
      | .notType why | .unmodelled why | .unfollowed why => out := out.push (part (.unfollowed why))
    | none =>
    match it.e with
    | .Subscript _ v i _ =>
      let args := match i with
        | .Tuple _ es _ => es.val
        | i => #[i]
      match typeTarget p fuel it.module (.inr v) with
      -- `Literal`'s arguments are values: constants.
      | .typing "Literal" =>
        for x in args do
          if !isLiteralValue x then
            out := out.push { part (.unfollowed "a Literal argument other than a str, int, bool or None constant") with range := x.ann }
      | .typing "Annotated" => work := work ++ (args.extract 0 1).map item
      | .typing x =>
        if typingGeneric? x == some true then work := work ++ (tupleArgs (x == "Tuple") args).map item
        else out := out.push (part (.unfollowed s!"a subscript of typing.{x}"))
      -- A class object, e.g. `type[K]`, reaches code that doesn't see which class it is.
      | .builtin "type" => out := out.push (part (.unfollowed "type[...], a class object that the rule doesn't follow"))
      | .builtin x =>
        if openBuiltins.contains x then
          out := out.push (part (.unfollowed s!"{x}[...], whose instances hold values of any type"))
        else if builtinGeneric? x == some true then work := work ++ (tupleArgs (x == "tuple") args).map item
        else out := out.push (part (.unfollowed s!"a subscript of {x}"))
      | .cls cm k =>
        match classStmt? p cm k with
        | some cs =>
          if isUserGeneric cs then
            work := work ++ args.map item
            if deep then
              let (subs, seen', all) := unseenSubclasses p seenClasses cm k
              seenClasses := seen'
              if !all then
                out := out.push (part (.unfollowed s!"the subclasses of the class {k}, which the rule couldn't all visit"))
              for (sm, sk) in subs do
                if let some scs := classStmt? p sm sk then
                  let (items, opens) := classWork p sm scs
                  work := work ++ items
                  out := out ++ opens
          else out := out.push (part (.unfollowed s!"a subscript of the class {k}, which isn't generic"))
        | none => out := out.push (part (.unfollowed s!"the class {k}, which isn't at its module's top level"))
      | _ => out := out.push (part (.unfollowed "a subscript of something other than a generic"))
    | .BinOp _ l (.BitOr _) r => work := (work.push (item l)).push (item r)
    | .Constant _ (.ConNone _) _ => pure ()
    | .Constant _ (.ConEllipsis _) _ =>
      out := out.push (part (.unfollowed "... other than as the last argument of tuple[T, ...]"))
    | .Constant _ (.ConString _ t) _ =>
      if t.val == "Any" || t.val == "typing.Any" then out := out.push (part .any)
      else if t.val == "object" then out := out.push (part .object)
      else out := out.push (part (.forwardReference t.val))
    | _ => out := out.push (part (.unfollowed "an annotation form that the rule doesn't follow"))
  if !work.isEmpty then
    out := out.push { reason := .unfollowed "a type too large to follow", module := m, range := a.ann }
  return out

/-- The starts of the generator expressions that are the sole positional argument, with no
keywords, of an eager builtin, of `join` on a string literal, or the second argument of
`str.join(s, g)`. -/
def eagerGeneratorStarts (ns : Array Node) : Std.HashSet Nat :=
  ns.foldl (fun s n => match n with
    | .expr (.Call _ f args kws) =>
      if !kws.val.isEmpty then s else
      match calleeView f, args.val.toList with
      | .Name _ x _, [g@(.GeneratorExp ..)] =>
        if eagerBuiltins.contains x.val then s.insert g.ann.start.byteIdx else s
      | .Attribute _ (.Constant _ (.ConString ..) _) a _, [g@(.GeneratorExp ..)] =>
        if a.val == "join" then s.insert g.ann.start.byteIdx else s
      | .Attribute _ (.Name _ ⟨_, "str"⟩ _) a _, [_, g@(.GeneratorExp ..)] =>
        if a.val == "join" then s.insert g.ann.start.byteIdx else s
      | _, _ => s
    | _ => s) {}

/-- The starts of the callees of the calls of a lazy builtin among `ns` that something consumes
once: the iterable of a `for` statement or of a comprehension's `for` clause, the first positional
argument of an eager builtin, with any other arguments (the sole positional one for `min` and
`max`, which would compare several), the sole argument of `join` on a string literal, or the
second argument of `str.join(s, …)`. -/
def lazyConsumedCallees (ns : Array Node) : Std.HashSet Nat :=
  let lazyCallee : expr SourceRange → Option Nat
    | .Call _ (.Name r f _) _ _ => if lazyBuiltins.contains f.val then some r.start.byteIdx else none
    | _ => none
  let add (s : Std.HashSet Nat) (e : Option (expr SourceRange)) : Std.HashSet Nat :=
    match e.bind lazyCallee with
    | some k => s.insert k
    | none => s
  ns.foldl (fun s n => match n with
    | .stmt (.For _ _ it ..) => add s (some it)
    | .expr (.ListComp _ _ gens) | .expr (.SetComp _ _ gens) | .expr (.DictComp _ _ _ gens)
    | .expr (.GeneratorExp _ _ gens) => gens.val.foldl (fun s g => match g with
      | .mk_comprehension _ _ it _ _ => add s (some it)) s
    | .expr (.Call _ f args _) =>
      let positional := args.val.filter fun | .Starred .. => false | _ => true
      match calleeView f with
      | .Name _ x _ =>
        if !eagerBuiltins.contains x.val || (args.val[0]? |>.any (· matches .Starred ..)) then s
        else if (x.val == "min" || x.val == "max") && args.val.size != 1 then s
        else add s (positional[0]?)
      | .Attribute _ (.Constant _ (.ConString ..) _) a _ =>
        if a.val == "join" && args.val.size == 1 then add s args.val[0]? else s
      | .Attribute _ (.Name _ ⟨_, "str"⟩ _) a _ =>
        if a.val == "join" && args.val.size == 2 then add s args.val[1]? else s
      | _ => s
    | _ => s) {}

/-- The kinds of comprehension, as CMPR-1's rejections name them. -/
inductive ComprehensionForm where
  | list
  | set
  | generator
  | dict
  deriving DecidableEq, Repr

/-- The form's name in a rejection's message. -/
def ComprehensionForm.text : ComprehensionForm → String
  | .list => "list comprehension"
  | .set => "set comprehension"
  | .generator => "generator expression"
  | .dict => "dict comprehension"

/-- The names that the target `t` of a dict comprehension's `for` clause binds, in order: a name,
or a tuple of two or more names, e.g. `region, names`; `none` for any other target, e.g. a
starred name, a nested tuple, a list or a one-element tuple. -/
@[expose] def dictTargetNames : expr SourceRange → Option (List String)
  | .Name _ x _ => some [x.val]
  | .Tuple _ es _ =>
    if es.val.size < 2 then none
    else es.val.toList.mapM fun
      | .Name _ x _ => some x.val
      | _ => none
  | _ => none

/-- The first name of `xs` that `seen` or an earlier name of `xs` holds. -/
@[expose] def firstRepeatFrom : List String → Std.HashSet String → Option String
  | [], _ => none
  | x :: xs, seen => if seen.contains x then some x else firstRepeatFrom xs (seen.insert x)

/-- The targets of the `for` clauses `gens`, in order. -/
@[expose] def comprehensionTargets (gens : List (comprehension SourceRange)) : List (expr SourceRange) :=
  gens.map fun | .mk_comprehension _ t _ _ _ => t

/-- Why CMPR-1 rejects a comprehension of form `form` with the `for` clauses `gens`, or `none`.
A list or set comprehension or a generator expression has one clause, whose target is a name. A
dict comprehension has one or more clauses, each target a name or a tuple of two or more names
(`dictTargetNames`), and binds no name twice, across its clauses too, which one hash set of the
names checks. -/
@[expose] def comprehensionShapeProblem (form : ComprehensionForm)
    (gens : List (comprehension SourceRange)) : Option String :=
  match form with
  | .dict =>
    if gens.isEmpty then some "a dict comprehension without a for clause"
    else match (comprehensionTargets gens).mapM dictTargetNames with
      | none => some "a dict comprehension target that isn't a name or a flat tuple of two or more names"
      | some names => (firstRepeatFrom names.flatten {}).map
        (s!"a comprehension that binds the name {·} twice")
  | form => match comprehensionTargets gens with
    | [.Name ..] => none
    | [_] => some "a comprehension target that isn't a name"
    | [] => some s!"a {form.text} without a for clause"
    | _ => some s!"a {form.text} with more than one for clause"

/-- The rejections of the restrictions' rules over one module. `c` is the module's name context
(`nameContext`), and `p` what the class rules know about the program. -/
def checkRestrictions (p : ProgramInfo) (c : NameContext) (stmts : Array (stmt SourceRange)) (ns : Array Node) :
    Array Rejection := Id.run do
  let m := c.module
  let rej rule r message : Rejection := { rule, module := m, message, range := r }
  let mut out : Array Rejection := #[]
  -- CGEN-2: a class statement only as a statement of the module body itself.
  let topLevel : Std.HashSet Nat := stmts.foldl (fun s st => match st with
    | .ClassDef r .. => s.insert r.start.byteIdx
    | _ => s) {}
  -- The class bodies, and the defs that are statements of a class body (methods).
  let classBodies : Array (Array (stmt SourceRange)) := ns.filterMap fun
    | .stmt (.ClassDef _ _ _ _ body ..) => some body.val
    | _ => none
  let methodStarts : Std.HashSet Nat := classBodies.foldl (fun s body => body.foldl
    (fun s st => match st with
      | .FunctionDef r .. | .AsyncFunctionDef r .. => s.insert r.start.byteIdx
      | _ => s) s) {}
  -- CGEN-5: in each class body, in order, the property names that `@N.setter` may follow.
  let mut allowedDecorators : Std.HashSet (Nat × Nat) := {}
  for body in classBodies do
    let mut props : Std.HashSet String := {}
    for st in body do
      match st with
      | .FunctionDef _ n _ _ decos .. =>
        for d in decos.val do
          let ok := match d with
            | .Name _ x _ => x.val == "property" || x.val == "classmethod" || x.val == "staticmethod"
            | .Attribute _ (.Name _ p _) a _ => a.val == "setter" && p.val == n.val && props.contains n.val
            | _ => false
          if ok then allowedDecorators := allowedDecorators.insert (d.ann.start.byteIdx, d.ann.stop.byteIdx)
        if decos.val.any (isNameDecorator "property") then props := props.insert n.val
      | _ => pure ()
  -- The decorators of every class statement, to tell `@dataclass` from other uses of `dataclass`.
  let classDecorators : Std.HashSet (Nat × Nat) := ns.foldl (fun s n => match n with
    | .stmt (.ClassDef _ _ _ _ _ decos _) =>
      decos.val.foldl (fun s d => s.insert (d.ann.start.byteIdx, d.ann.stop.byteIdx)) s
    | _ => s) {}
  -- The starts of the names and of the `...` constants in the annotations' trees: an annotation's
  -- names are types, and VALS-1 admits `...` there. Names and `...` constants start at bytes of
  -- their own (`sharedStarts`, `nestingProblem?`).
  let (annotationNames, annotationEllipses) : Std.HashSet Nat × Std.HashSet Nat :=
    ns.foldl (fun acc n => (annotations n).foldl (fun acc a =>
      (walkExpr #[] a).foldl (fun (names, ellipses) m => match m with
        | .expr (.Name r ..) => (names.insert r.start.byteIdx, ellipses)
        | .expr (.Constant r (.ConEllipsis _) _) => (names, ellipses.insert r.start.byteIdx)
        | _ => (names, ellipses)) acc) acc) ({}, {})
  -- The `...` of a stub's body (`isStubBody`), and of a class body that is only `...`.
  let stubEllipses : Std.HashSet Nat := ns.foldl (fun s n => match n with
    | .stmt (.FunctionDef _ _ _ body ..) | .stmt (.AsyncFunctionDef _ _ _ body ..) =>
      match (body.val[0]? : Option (stmt SourceRange)) with
      | some (.Expr _ e@(.Constant _ (.ConEllipsis _) _)) =>
        if isStubBody body.val then s.insert e.ann.start.byteIdx else s
      | _ => s
    | .stmt (.ClassDef _ _ _ _ body ..) => match body.val.toList with
      | [.Expr _ e@(.Constant _ (.ConEllipsis _) _)] => s.insert e.ann.start.byteIdx
      | _ => s
    | _ => s) {}
  let eager := eagerGeneratorStarts ns
  let consumed := lazyConsumedCallees ns
  for n in ns do
    match n with
    | .stmt (.ClassDef r cn bases kws body decos tps) =>
      if !topLevel.contains r.start.byteIdx then
        out := out.push (rej .nestedClass r s!"class {cn.val} not at the module's top level")
      if !tps.val.isEmpty then
        out := out.push (rej .typeParameters r s!"type parameters of class {cn.val}")
      -- A class keyword other than `metaclass=` goes to `__init_subclass__`, which isn't modelled;
      -- a TypedDict's `total=` goes to its metaclass, which the typing rules model for a literal
      -- `True` or `False`: CPython takes the truth value of any other value, which may run the
      -- program's `__bool__`. The metaclass rule decides `metaclass=` and `**`.
      let typedDict := bases.val.any fun
        | .Name xr _ _ => c.mustImport? xr == some ("typing", "TypedDict")
        | .Attribute _ v a _ => a.val == "TypedDict" && modulePath? c v == some "typing"
        | _ => false
      for kw in kws.val do
        let .mk_keyword kr k v := kw
        if let some k := k.val then
          if typedDict && k.val == "total" then
            if !isBoolLiteral v then
              out := out.push (rej .metaclass kr s!"total= of TypedDict {cn.val} other than a literal True or False")
          else if k.val != "metaclass" then
            out := out.push (rej .metaclass kr s!"the class keyword {k.val} of class {cn.val}, which __init_subclass__ receives")
      -- CGEN-8 and EQHS-1: only `@dataclass` or `@dataclass(...)` with literal known arguments,
      -- and frozen.
      let mut frozen := false
      let mut isDataclass := false
      let dataclassCount := (decos.val.filter fun d =>
        dataclassesMustBe? c (decoratorCallee d) == some "dataclass").size
      if dataclassCount > 1 then
        out := out.push (rej .classDecorator r s!"dataclass applied {dataclassCount} times to class {cn.val}")
      for d in decos.val do
        match d with
        | .Call _ f args kws =>
          if dataclassesMustBe? c f == some "dataclass" then
            isDataclass := true
            frozen := keywordTrue kws "frozen"
            if !args.val.isEmpty then
              out := out.push (rej .classDecorator d.ann s!"dataclass with positional arguments on class {cn.val}")
            for kw in kws.val do
              match kw with
              | .mk_keyword kr k v =>
                match k.val with
                | none => pure ()  -- `**`: the hashing rule rejects it.
                | some k =>
                  if !dataclassKnownKeywords.contains k.val then
                    out := out.push (rej .classDecorator kr s!"dataclass({k.val}=…) on class {cn.val}")
                  else if !isBoolLiteral v then
                    out := out.push (rej .classDecorator kr s!"dataclass({k.val}=…) with a computed value on class {cn.val}")
                  else if k.val == "slots" && keywordTrue kws "slots" then
                    out := out.push (rej .classDecorator kr s!"dataclass(slots=True) on class {cn.val}, which returns a new class")
                  else if k.val == "weakref_slot" && keywordTrue kws "weakref_slot" then
                    out := out.push (rej .classDecorator kr s!"dataclass(weakref_slot=True) on class {cn.val}, which needs slots=True")
          else out := out.push (rej .classDecorator d.ann s!"a decorator of class {cn.val} other than @dataclass")
        | f =>
          if dataclassesMustBe? c f == some "dataclass" then isDataclass := true
          else out := out.push (rej .classDecorator d.ann s!"a decorator of class {cn.val} other than @dataclass")
      if isDataclass && !frozen then
        out := out.push (rej .hashing r s!"dataclass {cn.val} without frozen=True")
      let bound := scopeBindings body.val
      if isDataclass then
        -- CPython 3.12's `@dataclass` raises ValueError for `order=True` with `eq=False`, and
        -- TypeError for `order=True` with a comparison of the class's own body. It takes a field's
        -- default from the class's attribute of the field's name, which a base or the metaclass
        -- `type` may bind, e.g. the method `type.mro` for a field `mro`.
        let dataclassKws := decos.val.findSome? fun
          | .Call _ f _ kws => if dataclassesMustBe? c f == some "dataclass" then some kws else none
          | _ => none
        let order := dataclassKws.any (keywordTrue · "order")
        if order && dataclassKws.any fun kws =>
            keywordValue? kws "eq" matches some (.Constant _ (.ConFalse _) _) then
          out := out.push (rej .classCreation r s!"dataclass {cn.val} with order=True and eq=False: CPython 3.12 raises ValueError")
        if order then
          for b in bound do
            if ["__lt__", "__le__", "__gt__", "__ge__"].contains b.name then
              out := out.push (rej .classCreation b.range s!"{b.name} of dataclass {cn.val} with order=True: CPython 3.12 raises TypeError")
        let worlds := match p.worlds[s!"{m}:{r.start.byteIdx}"]? with
          | some (.worlds ws) => ws
          | _ => []
        for st in body.val do
          if let .AnnAssign ar (.Name _ x _) _ v _ := st then
            if v.val.isNone && worlds.any (inheritedName p ·.mro.tail (mangle cn.val x.val)) then
              out := out.push (rej .classCreation ar s!"the field {x.val} of dataclass {cn.val}, whose name a base or the metaclass type binds: @dataclass takes that attribute as the field's default")
      -- SHAPE-2: the statements a class body may hold, and a field's name is bound by nothing else.
      let fieldNames : Std.HashSet String := body.val.foldl (fun s st => match st with
        | .AnnAssign _ (.Name _ x _) _ v _ => if v.val.isNone then s.insert x.val else s
        | _ => s) {}
      for b in bound do
        if fieldNames.contains b.name then
          out := out.push (rej .classBody b.range s!"the field {b.name} of class {cn.val} also bound in its body")
      for (st, i) in body.val.zipIdx do
        -- `(x): int` has `simple` 0: CPython 3.12 records no annotation for it, so `@dataclass`
        -- and TypedDict see no field.
        if let .AnnAssign ar (.Name ..) _ _ simple := st then
          if simple.value == 0 then
            out := out.push (rej .classBody ar s!"a parenthesized annotated target in class {cn.val}'s body, which declares no field: CPython 3.12 records no annotation for it")
        let ok := match st with
          | .FunctionDef .. | .AsyncFunctionDef .. | .Pass _ => true
          | .AnnAssign _ (.Name ..) _ v _ => v.val.isNone
          | .Expr _ (.Constant _ (.ConString ..) _) => i == 0
          | .Expr _ (.Constant _ (.ConEllipsis _) _) => true
          | .Assign _ ts v _ => match ts.val.toList, v with
            | [.Name _ ⟨_, "__slots__"⟩ _], .Tuple _ es _ | [.Name _ ⟨_, "__slots__"⟩ _], .List _ es _ =>
              es.val.all (strLit? · |>.isSome)
            | _, _ => false
          | .ClassDef .. => true  -- CGEN-2 rejects it.
          | _ => false
        if !ok then out := out.push (rej .classBody st.ann s!"a statement of class {cn.val}'s body other than a method, a field declaration, a literal __slots__ or a docstring")
    | .stmt (.FunctionDef r fname _ body decos ret _ tps)
    | .stmt (.AsyncFunctionDef r fname _ body decos ret _ tps) =>
      if !tps.val.isEmpty then
        out := out.push (rej .typeParameters r s!"type parameters of {fname.val}")
      for d in decos.val do
        if !(methodStarts.contains r.start.byteIdx &&
            allowedDecorators.contains (d.ann.start.byteIdx, d.ann.stop.byteIdx)) then
          out := out.push (rej .functionDecorator d.ann s!"a decorator of {fname.val}")
      -- Each allowed decorator wraps a plain function: `@property @property` raises TypeError.
      if decos.val.size > 1 then
        out := out.push (rej .functionDecorator r s!"{decos.val.size} decorators stacked on {fname.val}")
      -- CGEN-10: a stub's return annotation is required, and its return type is closed
      -- (`openParts`). Its parameters' annotations have no `Any`, and no name that the rule
      -- doesn't follow.
      if isStubBody body.val then
        match ret.val with
        | none => out := out.push (rej .stubContract r s!"the stub {fname.val} without a return annotation")
        | some a =>
          let params := (annotations n).filter (·.ann != a.ann)
          let paramParts := params.flatMap (openParts p m · (deep := false))
          if paramParts.any (fun x => match x.reason with | .any => true | _ => false) then
            out := out.push (rej .stubContract r s!"the stub {fname.val} with Any in its parameters' annotations")
          for x in paramParts do
            if let .unfollowed why := x.reason then
              out := out.push (rej .stubContract (if x.module == m then x.range else r)
                s!"the stub {fname.val} with a parameter annotation that the rule doesn't follow: {why}")
          for x in openParts p m a do
            let range := if x.module == m then x.range else a.ann
            let inCls := match x.cls with
              | some k => s!" (in class {k}{if x.module == m then "" else s!" of module {x.module}"})"
              | none => if x.module == m then "" else s!" (in module {x.module})"
            let f := fname.val
            out := out.push <| match x.reason with
              | .any => rej .stubContract range s!"the stub {f} returning Any{inCls}"
              | .object => rej .stubContract range s!"the stub {f} returning object{inCls}"
              | .bareGeneric =>
                rej .stubContract range s!"the stub {f} returning a generic without type arguments{inCls}"
              | .unfollowed why | .openModelClass why =>
                rej .stubContract range s!"the stub {f} returning a type that the rule doesn't follow: {why}{inCls}"
              | .unannotatedField fld =>
                rej .stubContract range s!"the stub {f} returning a value whose field {fld} has no annotation{inCls}"
              | .forwardReference s =>
                rej .stubForwardReference range s!"the stub {f} with the string annotation \"{s}\"{inCls}"
      match n with
      | .stmt (.AsyncFunctionDef ..) => out := out.push (rej .coroutine r s!"async def {fname.val}")
      | _ => pure ()
    | .stmt (.AsyncFor r ..) => out := out.push (rej .coroutine r "async for")
    | .stmt (.AsyncWith r ..) => out := out.push (rej .coroutine r "async with")
    | .stmt (.Global r _) => out := out.push (rej .globalNonlocal r "a global statement")
    | .stmt (.Nonlocal r _) => out := out.push (rej .globalNonlocal r "a nonlocal statement")
    | .stmt (.Match r ..) => out := out.push (rej .matchStatement r "a match statement")
    | .stmt (.TypeAlias r ..) => out := out.push (rej .typeParameters r "a type statement")
    | .expr (.Yield r _) | .expr (.YieldFrom r _) => out := out.push (rej .generator r "yield")
    | .expr (.Await r _) => out := out.push (rej .coroutine r "await")
    | .expr (.NamedExpr r _ _) => out := out.push (rej .walrus r "an assignment expression")
    | .expr (.Lambda r args _) =>
      match args with
      | .mk_arguments _ posonly _ vararg kwonly _ kwarg defaults =>
        if !posonly.val.isEmpty || vararg.val.isSome || !kwonly.val.isEmpty || kwarg.val.isSome ||
            !defaults.val.isEmpty then
          out := out.push (rej .lambdaParameters r "a lambda with parameters other than plain ones")
    | .expr (.ListComp r _ gens) => out := out ++ comprehensionRejections rej .list r gens.val
    | .expr (.SetComp r _ gens) => out := out ++ comprehensionRejections rej .set r gens.val
    | .expr (.DictComp r _ _ gens) => out := out ++ comprehensionRejections rej .dict r gens.val
    | .expr (.GeneratorExp r _ gens) =>
      out := out ++ comprehensionRejections rej .generator r gens.val
      if !eager.contains r.start.byteIdx then
        out := out.push (rej .generatorExpression r "a generator expression other than the sole argument of an eager builtin")
    | .expr (.Slice r ..) => out := out.push (rej .slice r "a slice")
    | .expr (.Dict r ks _) =>
      if ks.val.any (fun | .missing_expr _ => true | _ => false) then
        out := out.push (rej .dictUnpacking r "** in a dict display")
    | .expr (.Name r x (.Load _)) =>
      -- CMPR-4: a lazy builtin only where something consumes its iterator once.
      if lazyBuiltins.contains x.val && !consumed.contains r.start.byteIdx &&
          !annotationNames.contains r.start.byteIdx then
        out := out.push (rej .generatorExpression r s!"{x.val} other than called as the iterable of a for or a comprehension, or as the first argument of an eager builtin")
    | .expr (.Constant r k _) =>
      match k with
      | .ConBytes .. => out := out.push (rej .valueConstant r "a bytes constant")
      | .ConComplex .. => out := out.push (rej .valueConstant r "a complex constant")
      | .ConEllipsis _ =>
        if !annotationEllipses.contains r.start.byteIdx && !stubEllipses.contains r.start.byteIdx then
          out := out.push (rej .valueConstant r "... other than in an annotation, as a stub's body or as a class's whole body")
      | _ => pure ()
    | .expr (.Call r f _ _) =>
      -- CGEN-8: `dataclass` only as a class decorator.
      if (dataclassesMayBe c f).contains "dataclass" &&
          !classDecorators.contains (r.start.byteIdx, r.stop.byteIdx) then
        out := out.push (rej .classDecorator r "dataclass called other than as a class decorator")
    | _ => pure ()
  return out
where
  /-- CMPR-1 for one comprehension of form `form` (`comprehensionShapeProblem`): one `for` clause
  over a name, or for a dict comprehension, clauses over names and flat tuples of two or more
  names, no name bound twice; and CGEN-7 for each of its clauses: an `async for` clause makes it a
  coroutine's. -/
  comprehensionRejections (rej : Rule → SourceRange → String → Rejection) (form : ComprehensionForm)
      (r : SourceRange) (gens : Array (comprehension SourceRange)) : Array Rejection :=
    let shape := ((comprehensionShapeProblem form gens.toList).map (rej .comprehensionShape r ·)).toArray
    let async := gens.filterMap fun
      | .mk_comprehension _ _ _ _ flag =>
        let set := match flag with
          | .IntPos _ n | .IntNeg _ n => n.val != 0
        if set then some (rej .coroutine r "an async comprehension") else none
    shape ++ async

/-- What subscripting a class statement of the program gives in CPython 3.12. -/
inductive ClassSubscript where
  /-- A typing generic alias: the class declares type parameters, e.g. with `Generic[T]`. -/
  | typingAlias
  /-- A `types.GenericAlias`: the class inherits `__class_getitem__` from a builtin generic, e.g.
  `class K(list)`. -/
  | builtinAlias
  /-- A TypeError: nothing in the class's MRO defines `__class_getitem__`, e.g. `class K`. -/
  | raises
  /-- Something that the rules don't model, e.g. for a class with a decorator that may replace it. -/
  | unknown
  deriving BEq

/-- What a part of an annotation evaluates to, as far as CPython 3.12's `|` and subscripts care. -/
inductive AnnKind where
  /-- `None`. -/
  | none
  /-- A string, a forward reference, and whether it may be an expression (`isNoExpression`). -/
  | str (expression : Bool)
  /-- A builtin class, by its name, e.g. `int` or `list`. -/
  | builtinClass (name : String)
  /-- A class, and what subscripting it gives: a class statement of the program, or a class that
  the rules don't follow (`unknown`), e.g. a PySpec model class. -/
  | cls (subscript : ClassSubscript)
  /-- Another class-like value that `|` joins with a class but not with a string, e.g. a
  `types.UnionType` such as `int | str`. -/
  | otherClass
  /-- A builtin's generic alias, e.g. `list[int]`. -/
  | builtinAlias
  /-- A bare member of `typing`, by its name, e.g. `List`, `Optional` or `Any`. -/
  | typingForm (name : String)
  /-- A subscripted typing generic, e.g. `List[int]` or `Optional[int]`, which `|` joins with a
  string. -/
  | typingAlias
  /-- A subscripted typing form that is no type argument, e.g. `ClassVar[int]`. -/
  | specialSub (name : String)
  /-- A value that is no type, e.g. `5`, a function or a module. -/
  | notType
  /-- Something that the rules don't follow. -/
  | unknown
  deriving BEq

/-- The typing members that are no type argument, bare: `List[Optional]` and `Optional | int`
raise TypeError. A bare `Annotated` is a type argument, and `Any` is a class. -/
def typingSpecialForms : List String :=
  ["Optional", "Union", "Literal", "ClassVar", "Final", "Required", "NotRequired", "TypeGuard",
   "Concatenate", "Unpack"]

/-- The typing forms that take exactly one argument, which CPython 3.12 doesn't accept as a
tuple: `Optional[int,]` raises TypeError. -/
def typingSingleArgument : List String :=
  ["Optional", "ClassVar", "Final", "Required", "NotRequired"]

/-- The members of `typing` that `|` joins with a string in CPython 3.12: `Callable | "K"` is a
`Union`. -/
def typingJoinsString : List String :=
  ["AbstractSet", "AnyStr", "AsyncContextManager", "AsyncGenerator", "AsyncIterable",
   "AsyncIterator", "Awaitable", "ByteString", "Callable", "ChainMap", "Collection", "Container",
   "ContextManager", "Coroutine", "Counter", "DefaultDict", "Deque", "Dict", "FrozenSet",
   "Generator", "Hashable", "ItemsView", "Iterable", "Iterator", "KeysView", "List",
   "LiteralString", "Mapping", "MappingView", "Match", "MutableMapping", "MutableSequence",
   "MutableSet", "Never", "NoReturn", "OrderedDict", "Pattern", "Reversible", "Self", "Sequence",
   "Set", "Sized", "Tuple", "Type", "TypeAlias", "ValuesView"]

/-- The members of `typing` that are no types in CPython 3.12: its functions, including
`NamedTuple` and `TypedDict`, and the constant `TYPE_CHECKING`. -/
def typingNonTypes : List String :=
  ["NamedTuple", "TypedDict", "TYPE_CHECKING", "assert_never", "assert_type", "cast",
   "clear_overloads", "dataclass_transform", "final", "get_args", "get_origin", "get_overloads",
   "get_type_hints", "is_typeddict", "no_type_check", "no_type_check_decorator", "overload",
   "override", "reveal_type", "runtime_checkable"]

/-- What a kind is to `|` and to a typing generic's arguments: a special form (no type argument),
something joined with a string, or something else. -/
def AnnKind.special? : AnnKind → Option String
  | .typingForm y => if typingSpecialForms.contains y then some y else Option.none
  | .specialSub y => some y
  | _ => Option.none

/-- Whether `|` joins the kind with a string: a typing alias, or a bare typing member such as
`List` (`typingJoinsString`). -/
def AnnKind.joinsString : AnnKind → Bool
  | .typingAlias => true
  | .typingForm y => typingJoinsString.contains y
  | _ => false

/-- Whether the rules don't know what `|` does with the kind and a string: a class whose
metaclass or decorators they don't follow, or a bare typing member besides `Any`, `Annotated` and
those of `typingJoinsString`, e.g. `Generic`. -/
def AnnKind.stringJoinUnknown : AnnKind → Bool
  | .cls .unknown => true
  | .typingForm y => !typingJoinsString.contains y && y != "Any" && y != "Annotated"
  | _ => false

/-- Whether the kind is a type qualifier, which `Annotated`'s first argument may be: `ClassVar`
or `Final`, bare or subscripted. -/
def AnnKind.isQualifier : AnnKind → Bool
  | .typingForm y => y == "ClassVar" || y == "Final"
  | .specialSub y => y == "ClassVar[...]" || y == "Final[...]"
  | _ => false

/-- The kind of the bare typing member `y`. -/
def typingKind (y : String) : AnnKind :=
  if typingNonTypes.contains y then .notType else .typingForm y

/-- Whether a word that starts with a digit may be a number, alone or run into a keyword, which
CPython's tokenizer splits: e.g. `0x1f`, `1e5`, `1j`, `1_0` or `1or`. -/
def mayBeNumber (w : String) : Bool :=
  match w.toList.dropWhile fun ch => ch.isDigit || ch == '_' with
  | [] => true
  | rest@(ch :: _) =>
    "xXoObBeEjJ".toList.contains ch ||
      ["and", "else", "for", "if", "in", "is", "not", "or"].any (·.toList.isPrefixOf rest)

/-- Whether the string `s` is surely no expression to CPython 3.12, so that a typing generic
raises SyntaxError on it as a forward reference: e.g. `""`, `"class"`, `"1abc"`, `"a.1"` or
`"a..b"`. Only strings of ASCII letters, digits, `_` and `.` are decided; any other string may be
an expression, e.g. `"a or b"` or `"*K"`. -/
def isNoExpression (s : String) : Bool :=
  if s.isEmpty then true
  else if !s.all (fun ch => ch.isAlphanum || ch == '_' || ch == '.') then false
  else match s.splitOn "." with
    | first :: rest =>
      if first.isEmpty then false
      else if first.front.isDigit then rest.isEmpty && !mayBeNumber first
      else pythonKeywords.contains first || rest.any fun seg =>
        seg.isEmpty || seg.front.isDigit || pythonKeywords.contains seg ||
          ["None", "True", "False"].contains seg
    | [] => false

/-- What subscripting the class statement `cs` gives, from the kinds of its bases (`baseKind`).
Its decorators must keep the class (`keepClass`), and neither keywords nor its body may change
`__class_getitem__`. `__class_getitem__` comes from the first class of the MRO that has one, so
the bases must agree on it. A subclass of a typing generic that declares no type parameters of
its own isn't modelled. -/
def classSubscript (cs : stmt SourceRange) (keepClass : expr SourceRange → Bool)
    (baseKind : expr SourceRange → AnnKind) : ClassSubscript :=
  match cs with
  | .ClassDef _ _ bases kws body decos _ =>
    if isUserGeneric cs then .typingAlias
    else
      let definesGetitem := body.val.any fun s => (walkStmt #[] s).any fun
        | .stmt (.FunctionDef _ n ..) | .stmt (.AsyncFunctionDef _ n ..) => n.val == "__class_getitem__"
        | .expr (.Name _ x _) => x.val == "__class_getitem__"
        | _ => false
      if !kws.val.isEmpty || definesGetitem || !decos.val.all keepClass then .unknown
      else
        let sub (b : expr SourceRange) : ClassSubscript := match baseKind b with
          | .builtinClass "type" => .unknown
          | .builtinClass x =>
            match builtinGeneric? x with
            | some true => .builtinAlias
            | some false => .raises
            | Option.none => .unknown
          | .cls .raises => .raises
          | .cls .builtinAlias => .builtinAlias
          | _ => .unknown
        match (bases.val.map sub).filter (· != .raises) |>.toList with
        | [] => .raises
        | k :: ks => if k != .unknown && ks.all (· == k) then k else .unknown
  | _ => .unknown

/-- The program module that `e`, read in the program module `m`, denotes: a name bound once by an
import of a module (`import p`) or of a submodule (`from p import q`, `import p.q as q`), or a
submodule of one. -/
def annModule? (p : ProgramInfo) (m : String) : expr SourceRange → Option String
  | .Name _ v _ => match p.onlyBinding? m v.val with
    | some { source := .importModule path, .. } => some path
    | some { source := .importMember pm x, .. } =>
      if p.modules.contains s!"{pm}.{x}" && p.imports.fromRead pm x == .submodule then some s!"{pm}.{x}"
      else Option.none
    | _ => Option.none
  | .Attribute r v a _ => (annModule? p m v).bind fun q =>
    if p.modules.contains s!"{q}.{a.val}" && p.imports.read m r.start.byteIdx q a.val == .submodule
    then some s!"{q}.{a.val}" else Option.none
  | _ => Option.none

/-- Whether the program module `path` binds `y` exactly once, by a statement of its top level that
isn't a compound statement, and never deletes it or declares it `global`: then `path.y` is bound
once `path` has run. -/
def boundOnceAtTopLevel (p : ProgramInfo) (path y : String) : Bool :=
  match p.modules.get? path with
  | some mi => match mi.scope.getD y #[] with
    | #[b] => boundAtTopLevel mi.stmts b &&
      !((p.unstable.get? path).getD (unstableNames mi.nodes)).contains y
    | _ => false
  | Option.none => false

/-- A problem of an annotation: where it is, what it is, whether CPython 3.12 raises on it
(`true`) or the rules only don't model it yet (`false`), and the innermost alias whose value has
it, if it is in an alias's value. -/
abbrev AnnProblem := SourceRange × String × Bool × Option String

/-- What `annKind` has computed: the kinds and problems of the aliases that it has followed, by
the alias's module and the range of its value, and the kinds of the program classes, by module
and name. An alias or a class that is being followed has the entry `.unknown`, which running out
of fuel gives too, so an alias that reads itself, or a class among its own bases, stops there:
each alias's value and each class's bases are followed at most once. -/
structure KindMemo where
  aliases : Std.HashMap (String × Nat × Nat) (AnnKind × Array AnnProblem) := {}
  classes : Std.HashMap (String × String) AnnKind := {}

mutual

/-- What the annotation part `e`, read in the program module `m`, evaluates to (`AnnKind`), and
its problems: a `|` that CPython 3.12 can't evaluate (`int | "K"`, `None | None`,
`Optional | int`, `X | int` with `X = 5`); a subscript of something that isn't a generic
(`K[int]` for a plain class `K`); a typing generic with the wrong number of arguments
(`Optional[int, str]`, also `Optional[int,]`) or with a special form as an argument
(`List[Optional]`, `Annotated[Optional, "m"]`); a string that is no expression where a generic
compiles it (`List["class"]`); or a form that the rules don't follow, e.g. `Callable[...]`.
Names are followed through aliases bound once by an assignment and through imports of program
modules; a member of another program module that isn't bound once outside compound statements
(`boundOnceAtTopLevel`) is `unknown`, and `checkAnnotationNames` rejects it. An alias's problems
are reported at the name that reads it, at most one per read, and each alias and each class is
followed once (`KindMemo`).
`Literal[...]`'s arguments, and `Annotated`'s after the first, are values, which aren't checked.
A string that spells a chain, e.g. `"E"`, gets the chain's problems, as a later stage reads it as
that chain. `fuel` bounds the steps; running out gives `unknown`. -/
def annKind (p : ProgramInfo) (m : String) : Nat → expr SourceRange →
    StateM KindMemo (AnnKind × Array AnnProblem)
  | 0, _ => pure (.unknown, #[])
  | fuel + 1, e =>
    match e with
    | .Constant _ (.ConNone _) _ => pure (.none, #[])
    -- A later stage reads the chain that a string spells as that chain, so it gets the chain's
    -- problems too.
    | .Constant _ (.ConString _ s) _ => match stringChain? e.ann s.val with
      | some c => return (.str true, (← annKind p m fuel c).2)
      | Option.none => pure (.str !(isNoExpression s.val), #[])
    | .Constant .. => pure (.notType, #[])
    | .Name r x _ => nameKind p m fuel x.val r
    | .Attribute r v y _ => match annModule? p m v with
      | some "typing" => pure (typingKind y.val, #[])
      | some path =>
        if !p.modules.contains path then
          pure (if p.modelClasses.contains (path, y.val) then (.cls .unknown, #[]) else (.unknown, #[]))
        else if boundOnceAtTopLevel p path y.val then nameKind p path fuel y.val r
        else pure (.unknown, #[])
      | Option.none => pure (.unknown, #[])
    | .BinOp r l (.BitOr _) x => do
      let (kl, pl) ← annKind p m fuel l
      let (kx, px) ← annKind p m fuel x
      let ps := pl ++ px
      let err (why : String) : AnnKind × Array AnnProblem := (.unknown, ps.push (r, why, true, Option.none))
      let notYet (why : String) : AnnKind × Array AnnProblem := (.unknown, ps.push (r, why, false, Option.none))
      pure <| match kl.special?, kx.special? with
      | some y, _ | _, some y => err s!"the special form {y} as an operand of |"
      | Option.none, Option.none =>
      match kl, kx with
      | .unknown, _ | _, .unknown => notYet "an operand of | that the rules don't follow"
      -- A typing alias's `|` builds a `Union`, which compiles a string.
      | .str v, k | k, .str v =>
        if k.joinsString then
          if v then (.typingAlias, ps) else err "a string operand of | that is no expression"
        else if k.stringJoinUnknown then
          notYet "a string operand of | whose other operand the rules don't model yet"
        else err "a string operand of | whose other operand isn't a typing alias"
      | .none, .none => err "None | None"
      | kl, kx =>
        if kl.joinsString || kx.joinsString then (.typingAlias, ps)
        else if kl == .notType || kx == .notType then
          if kl == .cls .unknown || kx == .cls .unknown then
            notYet "an operand of | that the rules don't follow"
          else err "an operand of | that isn't a type"
        else (.otherClass, ps)
    | .Subscript r v i _ => do
      let args : Array (expr SourceRange) := match i with
        | .Tuple _ es _ => es.val
        | _ => #[i]
      let isTuple := match i with
        | .Tuple .. => true
        | _ => false
      -- The arguments' kinds and problems, each computed once.
      let argKinds ← args.mapM fun a => match a with
        | .List .. | .Constant _ (.ConEllipsis _) _ => pure (AnnKind.unknown, #[])
        | a => annKind p m fuel a
      -- The arguments' problems. A typing generic (`typing`) raises on a special form, except on
      -- a qualifier as `Annotated`'s first argument (`annotated`); a typing or a user generic
      -- (`strings`) raises on a string that is no expression. Only the first `n` arguments count.
      let argProblems (typing annotated strings : Bool) (n : Nat := args.size) : Array AnnProblem :=
        (args.zip argKinds |>.extract 0 n).foldl (fun acc (a, k, ps) =>
          match a with
          -- `Callable`'s parameter list, and `Tuple`'s `...`, are no types of their own.
          | .List .. | .Constant _ (.ConEllipsis _) _ => acc
          | a =>
            let acc := acc ++ ps
            let special : Option String := match k with
              | .typingForm "Generic" => some "Generic"
              | .typingForm "Protocol" => some "Protocol"
              | k => if annotated && k.isQualifier then Option.none else k.special?
            match k, special with
            | .str false, _ =>
              if strings then acc.push (a.ann, "a string that is no expression, as an argument of a generic", true, Option.none)
              else acc
            | _, some y =>
              if typing then acc.push (a.ann, s!"the special form {y} as an argument of a typing generic", true, Option.none)
              else acc
            | _, _ => acc) #[]
      let (kv, _) ← annKind p m fuel v
      pure <| match kv with
      | .typingForm y =>
        if y == "Literal" then (.typingAlias, #[])
        else
          let arity : Option (Nat × Nat) := match y with
            | "List" | "Set" | "FrozenSet" | "Type" => some (1, 1)
            | "Dict" => some (2, 2)
            | "Union" => some (1, 1000000)
            | "Annotated" => some (2, 1000000)
            | y => if typingSingleArgument.contains y then some (if isTuple then 2 else 1, 1) else Option.none
          let ps := match arity with
            | some (lo, hi) =>
              if args.size < lo || args.size > hi then
                #[(r, s!"{y} with {args.size} type arguments{if isTuple && typingSingleArgument.contains y then ", as a tuple" else ""}", true, Option.none)]
              else #[]
            | Option.none => #[]
          -- `Tuple[()]` stands for the type of the empty tuple, as `tuple[()]` does, which the rules
          -- don't model yet.
          let ps := if y == "Tuple" && args.isEmpty then
              ps.push (r, "Tuple with 0 type arguments", false, Option.none)
            else ps
          -- `Annotated`'s arguments after the first are values.
          let ps := ps ++ (if y == "Annotated" then argProblems true true true 1
            else argProblems true false true)
          if y == "ClassVar" || y == "Final" then
            (.specialSub s!"{y}[...]", ps.push (r, s!"a subscript of {y}, which the rules don't model yet", false, Option.none))
          else match typingGeneric? y with
            | some true => (.typingAlias, ps)
            | some false => (.unknown, ps.push (r, s!"a subscript of {y}, which isn't generic", true, Option.none))
            | Option.none => (.unknown, ps.push (r, s!"a subscript of {y}, which the rules don't model yet", false, Option.none))
      | .builtinClass x =>
        if builtinGeneric? x == some true then
          let arity := match x with
            | "dict" => (2, 2)
            | "tuple" => (1, 1000000)
            | _ => (1, 1)
          let ps := if args.size < arity.1 || args.size > arity.2 then
              #[(r, s!"{x} with {args.size} type arguments", false, Option.none)] else #[]
          (.builtinAlias, ps ++ argProblems false false false)
        else (.unknown, #[(r, s!"a subscript of {x}, which isn't generic", true, Option.none)])
      | .cls .typingAlias => (.typingAlias, argProblems false false true)
      -- `class K(list)` makes `K[int]` a `types.GenericAlias`, but `K` declares no type parameters.
      | .cls .builtinAlias => (.builtinAlias, (argProblems false false false).push
          (r, "a subscript of a class that declares no type parameters", false, Option.none))
      | .cls .raises => (.unknown, #[(r, "a subscript of a class that isn't generic", true, Option.none)])
      | .cls .unknown =>
        (.unknown, #[(r, "a subscript of a class that the rules don't model yet", false, Option.none)])
      | .notType => (.unknown, #[(r, "a subscript of a value that isn't a type", true, Option.none)])
      | .typingAlias | .builtinAlias | .specialSub _ =>
        (.unknown, #[(r, "a subscript of a type that is already subscripted", true, Option.none)])
      | .none | .str _ | .otherClass =>
        (.unknown, #[(r, "a subscript of a value that isn't generic", true, Option.none)])
      | .unknown => (.unknown, #[(r, "a subscript of something that the rules don't follow", false, Option.none)])
    | _ => pure (.unknown, #[])

/-- What the name `x`, read at `r` in the program module `m`, denotes (`annKind`). -/
def nameKind (p : ProgramInfo) (m : String) : Nat → String → SourceRange →
    StateM KindMemo (AnnKind × Array AnnProblem)
  | 0, _, _ => pure (.unknown, #[])
  | fuel + 1, x, r =>
    let scope := ((p.modules.get? m).map (·.scope)).getD {}
    match scope.getD x #[] with
    | #[] =>
      pure <| if builtinGeneric? x == some true then (.builtinClass x, #[])
      else if builtinNonTypes.contains x then (.notType, #[])
      else if allBuiltinsSet.contains x then (.builtinClass x, #[])
      else (.unknown, #[])
    | #[b] => match b.source with
      | .importMember "typing" y => pure (typingKind y, #[])
      | .importMember pm y =>
        if p.modules.contains pm then nameKind p pm fuel y r
        else pure (if p.modelClasses.contains (pm, y) then (.cls .unknown, #[]) else (.unknown, #[]))
      | .importModule _ => pure (.notType, #[])
      | .assign v => do
        let key := (m, v.ann.start.byteIdx, v.ann.stop.byteIdx)
        let (k, ps) ← match (← get).aliases[key]? with
          | some kp => pure kp
          | Option.none => do
            modify fun s => { s with aliases := s.aliases.insert key (.unknown, #[]) }
            let kp ← annKind p m fuel v
            modify fun s => { s with aliases := s.aliases.insert key kp }
            pure kp
        -- One of the alias's problems is reported where it is read, one on which CPython raises if
        -- there is one, so that each read gives at most one line however many problems the
        -- alias's value has. It names the innermost alias whose value has it.
        let best := (ps.find? (·.2.2.1)) <|> ps[0]?
        pure (k, best.toArray.map fun (_, why, raises, inner) => (r, why, raises, some (inner.getD x)))
      | .cls => do
        if let some k := (← get).classes[(m, x)]? then return (k, #[])
        modify fun s => { s with classes := s.classes.insert (m, x) .unknown }
        let k ← match classStmt? p m x with
          | some (cs@(.ClassDef _ _ bases _ _ _ _)) => do
            let kinds ← bases.val.mapM fun b => return (b.ann, (← annKind p m fuel b).1)
            let baseKind (b : expr SourceRange) : AnnKind :=
              ((kinds.find? (·.1 == b.ann)).map (·.2)).getD .unknown
            pure (.cls (classSubscript cs (keepsClass p fuel m {}) baseKind))
          | _ => pure .unknown
        modify fun s => { s with classes := s.classes.insert (m, x) k }
        return (k, #[])
      | .fn => pure (.notType, #[])
      | _ => pure (.unknown, #[])
    | _ => pure (.unknown, #[])

end

/-- The problems of the annotation `a` of the program module `m` (`annKind`), with the aliases
already followed in `memo`. -/
def annotationEvalProblems (p : ProgramInfo) (m : String) (a : expr SourceRange) :
    StateM KindMemo (Array AnnProblem) := do
  let size := p.modules.fold (fun n _ mi => n + mi.nodes.size) 0
  return (← annKind p m (4 * (size + (walkExpr #[] a).size) + 8) a).2

/-! ## Annotations as specs (ANNO-1)

Later stages read every annotation as a spec, also those that CPython 3.12 doesn't evaluate:
those inside function bodies, and string annotations. So each name of an annotation must stand
for a type that the rules model, bound once. -/

/-- The name that an attribute chain starts with, and its range. -/
def chainRoot? : expr SourceRange → Option (String × SourceRange)
  | .Name r x _ => some (x.val, r)
  | .Attribute _ v _ _ => chainRoot? v
  | _ => none

/-- A part of an annotation. -/
inductive AnnPart where
  /-- A name or an attribute chain in a type position, also the expression that a subscript
  subscripts (`head`) and the chain that a string spells (`fromString`). -/
  | leaf (e : expr SourceRange) (head fromString : Bool)
  /-- An argument of `Literal[...]`, a value. -/
  | literalArg (e : expr SourceRange)
  /-- `Annotated`'s metadata, a value. -/
  | value (e : expr SourceRange)
  /-- Any other form in a type position, e.g. a constant or a string that isn't a dotted name. -/
  | other (e : expr SourceRange)

/-- Whether `e` is `...`. -/
def isEllipsis : expr SourceRange → Bool
  | .Constant _ (.ConEllipsis _) _ => true
  | _ => false

/-- The parts of the annotation part `e` of the program module `m` (`AnnPart`). A subscript's
arguments are `Literal` values or `Annotated` metadata when what it subscripts is `typing.Literal`
or `typing.Annotated`, as `typeTarget` resolves it with `fuel`, whatever its spelling. A list is
a type expression only as `Callable`'s parameters (`params`), and `...` only as those or as the
second of exactly two arguments of a tuple type, as in `tuple[int, ...]`. A tuple inside a
subscript's arguments, as in `List[(int, str),]`, and `Literal[()]` are no type expressions. -/
def annParts (p : ProgramInfo) (m : String) (fuel : Nat) (params : Bool) :
    expr SourceRange → Array AnnPart
  | e@(.Name ..) | e@(.Attribute ..) => #[.leaf e false false]
  | .Subscript _ v i _ =>
    let head : Array AnnPart := match v with
      | .Name .. | .Attribute .. => #[.leaf v true false]
      | v => #[.other v]
    let target := typeTarget p fuel m (.inr v)
    let callable := match target with
      | .typing "Callable" => true
      | _ => false
    let tupleType := match target with
      | .typing "Tuple" | .builtin "tuple" => true
      | _ => false
    let args : Array AnnPart := match target, i with
      | .typing "Literal", .Tuple _ es _ => if es.val.isEmpty then #[.other i] else es.val.map .literalArg
      | .typing "Literal", i => #[.literalArg i]
      | .typing "Annotated", .Tuple _ es _ => es.val.attach.toList.zipIdx.toArray.flatMap fun (⟨x, _⟩, j) =>
        if j == 0 then annParts p m fuel false x else #[.value x]
      | _, .Tuple _ es _ => es.val.attach.toList.zipIdx.toArray.flatMap fun (⟨x, _⟩, j) =>
        if isEllipsis x then
          if (tupleType && es.val.size == 2 && j == 1) || (callable && j == 0) then #[] else #[.other x]
        else annParts p m fuel (callable && j == 0) x
      | _, i => if isEllipsis i then #[.other i] else annParts p m fuel false i
    head ++ args
  | .BinOp _ l (.BitOr _) r => annParts p m fuel false l ++ annParts p m fuel false r
  | e@(.List _ es _) =>
    if params then es.val.attach.flatMap fun ⟨x, _⟩ => annParts p m fuel false x
    else #[.other e]
  | e@(.Constant _ (.ConString _ s) _) =>
    if s.val == "None" then #[]
    else match stringChain? e.ann s.val with
      | some c => #[.leaf c false true]
      | none => #[.other e]
  | .Constant _ (.ConNone _) _ => #[]
  | e => #[.other e]
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals (try have := ann_mem_sizeOf ‹_ ∈ _›)
  all_goals (try have := List.sizeOf_lt_of_mem ‹_ ∈ _›)
  all_goals omega

/-- A problem of an annotation's part: whether it is no type at all (`true`, by design) or a type
that the rules don't model yet (`false`), and why. -/
abbrev PartProblem := Bool × String

/-- A problem of an alias's value (`PartProblem`), with the name of the alias whose own value has
it: for an alias of an alias, the innermost one. -/
abbrev AliasProblem := PartProblem × String

/-- The problems of the aliases that `aliasProblem` has checked, by the alias's module and the
range of its value. An alias that is being checked has the entry of an alias that reads itself, so
each alias's value is checked at most once. -/
abbrev ProblemMemo := Std.HashMap (String × Nat × Nat) (Option AliasProblem)

/-- Why the attribute chain `e` of the program module `m` reads a member of another program
module that it doesn't bind exactly once at its top level, outside compound statements, if it
does. -/
def memberProblem (p : ProgramInfo) (m : String) : expr SourceRange → Option String
  | e@(.Attribute _ v y _) => (annModule? p m v).bind fun path =>
    if p.modules.contains path && (annModule? p m e).isNone && !boundOnceAtTopLevel p path y.val then
      some s!"{path} doesn't bind {y.val} exactly once, outside compound statements"
    else none
  | _ => none

/-- Why `Annotated`'s metadata `x`, read in the program module `m`, may run code, if it may: only
a constant, a name and an attribute chain of a module are admitted. -/
def metadataProblem (p : ProgramInfo) (tfuel : Nat) (m : String) (x : expr SourceRange) :
    Option PartProblem :=
  match x with
  | .Constant .. | .UnaryOp _ (.USub _) (.Constant ..) | .Name .. => none
  | .Attribute _ v y _ => match typeTarget p tfuel m (.inr v) with
    | .module _ => none
    | _ => some (true, s!"Annotated metadata that reads the attribute {y.val} of something other than a module")
  | _ => some (true, "Annotated metadata other than a constant, a name or a module's attribute")

/-- Why some attribute of the chain `e`, read in the program module `m`, reads a member of another
program module that it doesn't bind exactly once at its top level (`memberProblem`), if one does. -/
def chainMemberProblem (p : ProgramInfo) (m : String) (e : expr SourceRange) : Option String :=
  ((walkExpr #[] e).filterMap fun
    | .expr x@(.Attribute ..) => memberProblem p m x
    | _ => none)[0]?

/-- Why the chain `e` that a string spells, in the value of an alias of the program module `m`,
doesn't stand for single bindings, if it doesn't: its first name must be a builtin, or be bound
exactly once at `m`'s top level, outside compound statements, and never deleted or declared
`global` (`boundOnceAtTopLevel`); each member of another program module that it reads must be
bound so too (`chainMemberProblem`). -/
def stringChainProblem (p : ProgramInfo) (m : String) (e : expr SourceRange) : Option String :=
  let root : Option String := (chainRoot? e).bind fun (nm, _) =>
    match p.modules.get? m with
    | none => some s!"nothing binds {nm}"
    | some mi => match mi.scope.getD nm #[] with
      | #[] => if allBuiltinsSet.contains nm then none else some s!"nothing binds {nm}"
      | #[b] =>
        if !boundAtTopLevel mi.stmts b then some s!"the module binds {nm} under a compound statement"
        else if boundOnceAtTopLevel p m nm then none
        else some s!"a global statement declares {nm}"
      | _ => some s!"the module binds {nm} more than once"
  root <|> chainMemberProblem p m e

mutual

/-- The problem of the name or attribute chain `e` in a type position of the program module `m`,
if any: an attribute of something other than a module (which may run a getter); a function, a
builtin function, a PySpec model function or a value; a bare special form anywhere but as what a
subscript subscripts, e.g. `Optional`, `list[Optional]` or `List["Optional"]`, and a bare
`Annotated`; `Required[...]` or `NotRequired[...]`, which only the top of a TypedDict's item may
have (`checkAnnotationNames`); an alias of something that isn't a type; a name that the rule
doesn't follow to a single binding, e.g. one that another program module binds twice; or a PySpec model's type alias, which the rules don't read as a type yet. A
chain that a string spells (`fromString`) also gets the problems that other rules find for a
name in code: a member that the rules don't model, or a module. `tfuel` is `typeTarget`'s fuel,
and `fuel` bounds the aliases followed, and `reader` is the module of the annotation. -/
def leafProblem (p : ProgramInfo) (tfuel : Nat) (reader : String) : Nat → String → expr SourceRange → Bool → Bool →
    StateM ProblemMemo (Option PartProblem)
  | 0, _, _, _, _ => pure (some (false, "an alias chain too long to follow"))
  | fuel + 1, m, e, head, fromString => do
    -- An attribute of a module: the rules that read modules report one that they don't model.
    let base : Option (Option PartProblem) := match e with
      | .Attribute _ v y _ => match typeTarget p tfuel m (.inr v) with
        | .module _ => none
        | .unmodelled _ => some (if fromString then some (false, chainText e) else none)
        | _ => some (some (true, s!"the attribute {y.val} of something other than a module"))
      | _ => none
    if let some b := base then return b
    match typeTarget p tfuel m (.inr e) with
    | .typing x =>
      pure <| if (typingGeneric? x).isNone then
        if !fromString then none
        else if typingNonTypes.contains x then some (true, s!"typing.{x}")
        else some (false, s!"typing.{x}")
      else if x == "TypedDict" then
        if fromString then some (true, "a bare TypedDict") else none
      -- A special form is no type, as the whole annotation or as an argument.
      else if !head && (x == "Annotated" || typingSpecialForms.contains x) then
        some (true, s!"the bare special form {x}")
      -- `checkAnnotationNames` admits these at the top of a TypedDict's item.
      else if head && (x == "Required" || x == "NotRequired") then
        some (true, s!"{x}[...] outside the top of a TypedDict item")
      else none
    | .builtin x =>
      pure <| if builtinFunctions.contains x then some (true, s!"the function {x}") else none
    | .cls cm k =>
      pure <| if (classStmt? p cm k).isNone && fromString then
        some (false, s!"the class {k}, which isn't at its module's top level")
      else none
    | .model .. => pure none
    | .modelAlias q k => pure (some (false, s!"the type alias {q}.{k} of a PySpec model"))
    | .alias am v => do
      let r ← aliasProblem p tfuel reader fuel am (chainText e) v
      pure (r.map fun ((d, why), name) => (d, s!"the alias {name}, whose value is {why}"))
    | .module q => pure <| if fromString then some (true, s!"the module {q}") else none
    | .notType why => pure (some (true, why))
    | .unmodelled _ => pure <| if fromString then some (false, chainText e) else none
    | .unfollowed why => pure (some (true, why))

/-- The first problem of the value `v` of the alias `name` of the program module `m` as a type
expression (`leafProblem`), computed once per alias (`ProblemMemo`), with the name of the alias
whose own value has it, preferring a problem that is no type at all: any form that isn't a type
expression, e.g. a constant or a call, is one, and so is an alias that reads itself, or a string
whose names aren't bound once at the module's top level (`stringChainProblem`). A string in the
value of an alias of a module other than the annotation's (`reader`) isn't followed:
`typing.get_type_hints` reads it in `reader`. -/
def aliasProblem (p : ProgramInfo) (tfuel : Nat) (reader : String) : Nat → String → String → expr SourceRange →
    StateM ProblemMemo (Option AliasProblem)
  | 0, _, name, _ => pure (some ((false, "an alias chain too long to follow"), name))
  | fuel + 1, m, name, v => do
    let key := (m, v.ann.start.byteIdx, v.ann.stop.byteIdx)
    if let some r := (← get)[key]? then return r
    modify (·.insert key (some ((true, "an alias that reads itself"), name)))
    -- The first problem that is no type at all, or else the first one.
    let mut r : Option AliasProblem := none
    for part in annParts p m tfuel false v do
      if r.any (·.1.1) then break
      let r' ← (match part with
        | .leaf e head fromString =>
          -- `typing.get_type_hints` reads a string in the module of the annotation (`reader`), which
          -- the rules don't follow for an alias of another module.
          if fromString && m != reader then
            pure (some ((false, s!"the string {chainText e}, which typing.get_type_hints reads in {reader}, not in {m}"), name))
          else
          -- A string's names are checked as at the alias's module's top level.
          match (if fromString then stringChainProblem p m e else none) with
          | some why => pure (some ((true, s!"the string {chainText e}, where {why}"), name))
          | none =>
          -- An alias of an alias passes on the innermost alias's problem.
          match typeTarget p tfuel m (.inr e) with
          | .alias am v' => aliasProblem p tfuel reader fuel am (chainText e) v'
          | _ => do
            let pp ← leafProblem p tfuel reader fuel m e head fromString
            pure (pp.map (·, name))
        | .literalArg x => pure (if isLiteralValue x then none
            else some ((true, "a Literal argument other than a str, int, bool or None constant"), name))
        | .value x => pure ((metadataProblem p tfuel m x).map (·, name))
        | .other (.Constant _ (.ConString _ t) _) =>
          pure (some ((false, s!"the string {t.val}, which isn't a dotted name"), name))
        | .other _ => pure (some ((true, "no type expression"), name)) : StateM ProblemMemo (Option AliasProblem))
      if r.isNone || r'.any (·.1.1) then r := r' <|> r
    modify (·.insert key r)
    return r

end

/-! ## Constants as specs

A later stage reads an annotation as a spec, so a constant that a parameter's default or an
annotated assignment gives must be a value of the annotation as the rules resolve it:
`IntAlias = int` then `def f(x: IntAlias = "a")` is rejected, although PyLate v0 reads `IntAlias`
as any value (`default-annotation`), and so is `x: int = "a"`. -/

/-- The class of the constant `d`, as a builtin's name, or `None`; `none` for any other
expression. -/
def constantClass? : expr SourceRange → Option String
  | .Constant _ (.ConNone _) _ => some "None"
  | .Constant _ (.ConTrue _) _ | .Constant _ (.ConFalse _) _ => some "bool"
  | .Constant _ (.ConPos ..) _ | .Constant _ (.ConNeg ..) _ => some "int"
  | .UnaryOp _ (.USub _) (.Constant _ (.ConPos ..) _) => some "int"
  | .Constant _ (.ConFloat ..) _ | .UnaryOp _ (.USub _) (.Constant _ (.ConFloat ..) _) => some "float"
  | .Constant _ (.ConString ..) _ => some "str"
  | _ => none

/-- A constant's value with its class, so that two constants are equal exactly when their keys
are: `1` and `True` differ. `none` for any other expression. -/
def constantKey? : expr SourceRange → Option String
  | .Constant _ (.ConNone _) _ => some "None"
  | .Constant _ (.ConTrue _) _ => some "bool:True"
  | .Constant _ (.ConFalse _) _ => some "bool:False"
  | .Constant _ (.ConPos _ n) _ => some s!"int:{n.val}"
  | .Constant _ (.ConNeg _ n) _ | .UnaryOp _ (.USub _) (.Constant _ (.ConPos _ n) _) =>
    some (if n.val == 0 then "int:0" else s!"int:-{n.val}")
  | .Constant _ (.ConString _ t) _ => some s!"str:{t.val}"
  | _ => none

/-- Whether the builtin class `x`, as a spec, admits a value of the builtin class `k` (or `None`):
`k` itself, `object`, and the promotions of PEP 484 (`bool` to `int`, `int` and `bool` to
`float`, those and `float` to `complex`). -/
def builtinAdmits (x k : String) : Bool :=
  x == k || x == "object" || (x == "int" && k == "bool") ||
    (x == "float" && (k == "int" || k == "bool")) ||
    (x == "complex" && (k == "int" || k == "bool" || k == "float"))

/-- The answers of `specAdmitsConstantM` for the aliases that it has followed, by the alias's
module and the range of its value. -/
abbrev AdmitsMemo := Std.HashMap (String × Nat × Nat) Bool

/-- Whether the annotation `a` of the program module `m`, read as a spec (`typeTarget`, with
`tfuel`), admits the constant `d` of class `k`: a builtin class that admits `k` (`builtinAdmits`),
`Any`, `None` for `None`, `Optional`, a union or `|` with such a member, `Annotated`,
`Required`, `NotRequired`, `ClassVar` or `Final` of such a type, a bare `ClassVar`, `Final` or
`TypeAlias`, which don't restrict the value, a `Literal` with `d` among its values, a string that
spells such a type, or an alias of one. Every other form, e.g. a class of the program, gives
`false`. Each alias is followed once (`AdmitsMemo`), and an alias that reads itself gives `false`.
Only an alias step uses a unit of `fuel`, so a chain of `n` aliases needs `n` units, however large
their values are. -/
def specAdmitsConstantM (p : ProgramInfo) (tfuel : Nat) (k : String) (d : expr SourceRange) :
    Nat → String → expr SourceRange → StateM AdmitsMemo Bool
  | 0, _, _ => pure false
  | fuel + 1, m, a => do
    let target? : Option TypeTarget := match a with
      | .Constant r (.ConString _ t) _ => (stringChain? r t.val).map (typeTarget p tfuel m <| .inr ·)
      | .Name .. | .Attribute .. => some (typeTarget p tfuel m (.inr a))
      | _ => none
    match target? with
    | some (.builtin x) => return builtinAdmits x k
    | some (.typing "Any") | some (.typing "ClassVar") | some (.typing "Final")
    | some (.typing "TypeAlias") => return true
    | some (.alias am v) =>
      let key := (am, v.ann.start.byteIdx, v.ann.stop.byteIdx)
      if let some b := (← get)[key]? then return b
      modify (·.insert key false)
      let b ← specAdmitsConstantM p tfuel k d fuel am v
      modify (·.insert key b)
      return b
    | some _ => return false
    | none =>
    match a with
    | .Constant _ (.ConNone _) _ => return k == "None"
    | .BinOp _ l (.BitOr _) r =>
      if ← specAdmitsConstantM p tfuel k d (fuel + 1) m l then return true
      specAdmitsConstantM p tfuel k d (fuel + 1) m r
    | .Subscript _ v i _ =>
      let head := typeTarget p tfuel m (.inr v)
      -- `Optional`'s and `Union`'s arguments are its members; the other forms wrap their first.
      let members := (head matches .typing "Optional" | .typing "Union")
      if (head matches .typing "Optional") && k == "None" then return true
      if (head matches .typing "Literal") then
        let args := match i with
          | .Tuple _ es _ => es.val
          | i => #[i]
        return args.any fun x => (constantKey? x).isSome && constantKey? x == constantKey? d
      if !(members || (head matches .typing "Annotated" | .typing "Required" | .typing "NotRequired"
          | .typing "ClassVar" | .typing "Final")) then
        return false
      match i with
      | .Tuple _ es _ =>
        (if members then es.val.attach else es.val.attach.extract 0 1).anyM fun ⟨x, _⟩ =>
          specAdmitsConstantM p tfuel k d (fuel + 1) m x
      | i => specAdmitsConstantM p tfuel k d (fuel + 1) m i
    | _ => return false
termination_by fuel _ a => (fuel, sizeOf a)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.right; have := ann_mem_sizeOf ‹_ ∈ _›; omega)

/-- The fuel of `specAdmitsConstant`: `typeTarget`'s, two units for each name that the program's
modules bind and for each of their nodes, and one unit for each such name, so that no chain of
aliases runs out. -/
def constantSpecFuel (p : ProgramInfo) : Nat × Nat :=
  let names := p.modules.fold (fun s _ mi => s + mi.scope.size) 0
  let size := p.modules.fold (fun s _ mi => s + mi.nodes.size) 0
  (2 * (names + size) + 2, names + 1)

/-- Whether the annotation `a` of the program module `m`, read as a spec, admits the constant `d`
of class `k` (`specAdmitsConstantM`), with a memo of its own and the fuel `fuel`
(`constantSpecFuel`). -/
def specAdmitsConstant (p : ProgramInfo) (fuel : Nat × Nat) (m k : String)
    (d a : expr SourceRange) : Bool :=
  (specAdmitsConstantM p fuel.1 k d fuel.2 m a).run' {}

/-- The rejections of an annotated parameter's default, in the program module `m` of nodes `ns`:
a constant that isn't a value of the parameter's annotation read as a spec (`specAdmitsConstant`),
or a default that isn't a constant, e.g. `1 + 1`, whose type the pass doesn't decide. A `...`
default is left to the rule for `...` outside a stub's body, and a parameter without an
annotation admits any value. -/
def checkDefaultSpecs (p : ProgramInfo) (m : String) (ns : Array Node) : Array Rejection :=
  let fuel := constantSpecFuel p
  ns.flatMap fun n =>
    let args? : Option (arguments SourceRange) := match n with
      | .stmt (.FunctionDef _ _ args ..) | .stmt (.AsyncFunctionDef _ _ args ..) => some args
      | _ => none
    match args? with
    | none => #[]
    | some (.mk_arguments _ posonly pos _ kwonly kwDefaults _ defaults) =>
      let params := posonly.val ++ pos.val
      let paired := (params.extract (params.size - defaults.val.size) params.size).zip defaults.val ++
        (kwonly.val.zip kwDefaults.val).filterMap fun
          | (a, .some_expr _ d) => some (a, d)
          | (_, .missing_expr _) => none
      paired.filterMap fun (.mk_arg _ x ann _, d) =>
        match ann.val, constantClass? d with
        | some a, some k =>
          if specAdmitsConstant p fuel m k d a then none
          else
            let message := s!"the default of {x.val}, which isn't a value of its annotation read as a spec"
            some ({ rule := .annotations, module := m, range := d.ann, message } : Rejection)
        | some _, none =>
          if let .Constant _ (.ConEllipsis _) _ := d then none
          else
            let message := s!"the default of {x.val}, which isn't a constant, so the pass doesn't decide yet whether it is a value of the annotation"
            some ({ rule := .defaultAnnotation, module := m, range := d.ann, message } : Rejection)
        | _, _ => none

/-- Whether the program class of key `key` is a TypedDict in every world. -/
def isTypedDictClass (p : ProgramInfo) (key : String) : Bool :=
  match p.worlds[key]? with
  | some (.worlds ws) => !ws.isEmpty && ws.all (·.typedDict)
  | _ => false

/-- The rejections of the private items of the program classes of module `m` that may be
TypedDicts: CPython 3.12 renames an item `__k` of class `TD` to `_TD__k` (`mangle`), e.g. in
`TD.__annotations__`, but `typedDictItems` and the rules that check a TypedDict's values read the
item as written. -/
def checkTypedDictPrivateItems (p : ProgramInfo) (m : String) (ns : Array Node) :
    Array Rejection :=
  ns.flatMap fun
    | .stmt (.ClassDef cr cn _ _ body ..) =>
      let typedDict := match p.classes.get? s!"{m}:{cr.start.byteIdx}" with
        | some c => match p.worlds[c.key]? with
          | some (.worlds ws) => ws.any (·.typedDict)
          | _ => false
        | none => false
      if !typedDict then #[] else body.val.filterMap fun
        | .AnnAssign _ (.Name xr x _) .. =>
          let renamed := mangle cn.val x.val
          if renamed == x.val then none else
            some { rule := .unmodelledSyntax, module := m, range := xr
                   message := s!"the private item {x.val} of TypedDict {cn.val}, which CPython 3.12 renames to {renamed}" }
        | _ => none
    | _ => #[]

/-- The items of the program TypedDict class of key `key` and of the program classes among its
bases, transitively: each item's name, the module of its class, and its annotation. A worklist
takes each class once, also in a diamond of bases. -/
def typedDictItems (p : ProgramInfo) (key : String) : Array (String × String × expr SourceRange) :=
  Id.run do
  let mut out : Array (String × String × expr SourceRange) := #[]
  let mut seen : Std.HashSet String := {key}
  let mut work : Array String := #[key]
  for _ in [0:p.classes.size + 1] do
    let some k := work.back? | break
    work := work.pop
    let some c := p.classes.get? k | continue
    if let some (.ClassDef _ _ _ _ body ..) := classStmt? p c.module c.name then
      for st in body.val do
        if let .AnnAssign _ (.Name _ x _) a ⟨_, none⟩ _ := st then
          out := out.push (x.val, c.module, a)
    for b in c.bases do
      for bk in b.classKeys do
        if !seen.contains bk then
          seen := seen.insert bk
          work := work.push bk
  return out

/-- The rejections of the constants that an annotated assignment or a call of a program TypedDict
gives in the program module `m` of nodes `ns`, as `checkDefaultSpecs` checks a default:
- the constant value of an annotated assignment, at any level and to any target, e.g.
  `x: int = "a"` or `self.x: int = "a"`, must be a value of its annotation read as a spec;
- when the annotation names a program class that is a TypedDict in every world, directly or
  through a string, each constant value of a str key of a dict display that it gets, e.g.
  `t: TD = {"x": "a"}`, must be a value of every item of that name that the class or its bases
  declare (`typedDictItems`), and so must each constant keyword argument of a call of such a
  class, and each constant value of a str key of a dict display that the call gets as its one
  positional argument, e.g. `TD(x="a")` or `TD({"x": "a"})`, when the call names the class by
  its class statement in the module, an import, or a module's attribute.
Any other value isn't checked. -/
def checkAssignedSpecs (p : ProgramInfo) (m : String) (ns : Array Node) : Array Rejection :=
  let fuel := constantSpecFuel p
  let bad (r : SourceRange) (message : String) : Rejection :=
    { rule := .annotations, module := m, range := r, message }
  -- The program TypedDict that the annotation or callee `e` names, by its key and its name.
  let typedDict? (e : expr SourceRange) : Option (String × String) :=
    let e := match e with
      | .Constant r (.ConString _ t) _ => (stringChain? r t.val).getD e
      | e => e
    match typeTarget p fuel.1 m (.inr e) with
    | .cls cm cn => if isTypedDictClass p s!"{cm}:{cn}" then some (s!"{cm}:{cn}", cn) else none
    | _ => none
  -- The rejections of the constants `pairs`, by their keys, that the TypedDict `cls` of key `key`
  -- gets; `what` names the value of a key.
  let itemValues (key cls : String) (what : String → String)
      (pairs : Array (String × expr SourceRange)) : Array Rejection :=
    let items := typedDictItems p key
    pairs.filterMap fun (kn, x) => (constantClass? x).bind fun k =>
      if items.all fun (n, im, ia) => n != kn || specAdmitsConstant p fuel im k x ia then none
      else some (bad x.ann
        s!"{what kn}, which isn't a value of the item {kn} of the TypedDict {cls} read as a spec")
  let strKeys (ks : Array (StrataPython.opt_expr SourceRange)) (vs : Array (expr SourceRange)) :
      Array (String × expr SourceRange) :=
    (ks.zip vs).filterMap fun
      | (.some_expr _ kx, x) => (strLit? kx).map (·, x)
      | _ => none
  ns.flatMap fun
    | .stmt (.AnnAssign _ t a ⟨_, some v⟩ _) =>
      let what := match t with
        | .Name .. | .Attribute .. => chainText t
        | _ => "the target"
      match constantClass? v, v with
      | some k, _ =>
        if specAdmitsConstant p fuel m k v a then #[]
        else
          #[bad v.ann s!"the value of {what}, which isn't a value of its annotation read as a spec"]
      | none, .Dict _ ks vs => match typedDict? a with
        | some (key, cls) =>
          itemValues key cls (s!"the value of the key {·} of {what}") (strKeys ks.val vs.val)
        | none => #[]
      | none, _ => #[]
    | .expr (.Call _ f args kws) =>
      let named := match f with
        | .Name _ x _ => match p.onlyBinding? m x.val with
          | some { source := .cls, .. } | some { source := .importMember .., .. } => true
          | _ => false
        | .Attribute _ v _ _ => (annModule? p m v).isSome
        | _ => false
      match (if named then typedDict? f else none) with
      | some (key, cls) =>
        let keywords := kws.val.filterMap fun
          | .mk_keyword _ k x => k.val.map (·.val, x)
        let positional := match args.val with
          | #[.Dict _ ks vs] => strKeys ks.val vs.val
          | _ => #[]
        itemValues key cls (s!"the value of {·} in a call of {chainText f}")
          (positional ++ keywords)
      | none => #[]
    | _ => #[]

/-- The rejections of ANNO-1's rule: every annotation, evaluated or not, is a type expression whose
names stand for types that the rules model, bound once.
- Each name that an annotation reads is a builtin, or is bound exactly once in the module's scope,
  by a statement of the module body that isn't a compound statement, and never deleted or stored
  through `global` or `nonlocal`. No function or class scope around the annotation binds it. Inside
  a class, it isn't private (`__x`), since CPython renames it there.
- An evaluated annotation also reads only names bound before it, and must evaluate in CPython 3.12
  (`annotationEvalProblems`). Evaluated annotations are those of a function's parameters and
  return, and of an annotated assignment whose innermost scope is a module or a class body. The
  others, an annotated assignment in a function body and every string annotation, are deferred:
  a name may be bound after them, and stands for its single binding.
- Each name or attribute chain in a type position, also the one that a string spells, stands for
  a type (`leafProblem`), and each other form is a type expression (`annParts`). A `Literal`
  argument is a constant, and `Annotated`'s metadata is a constant, a name or a module's attribute
  (`metadataProblem`). Only the top of an item of a TypedDict, i.e. an annotated assignment in the
  body of a class that is a TypedDict in every world, may have `Required[...]` or
  `NotRequired[...]`, also inside `Annotated`'s first argument or `ReadOnly[...]`.
- Each member of another program module that an annotation reads, also through a string, is bound
  once at that module's top level (`memberProblem`).

`scopes` is the module's `scopeTable`. -/
def checkAnnotationNames (p : ProgramInfo) (m : String) (stmts : Array (stmt SourceRange))
    (ns : Array Node) (scopes : ScopeTable := scopeTable ns) : Array Rejection := Id.run do
  let rej r message : Rejection := { rule := .annotations, module := m, message, range := r }
  let notYet r why : Rejection :=
    { rule := .unmodelledMember, module := m, range := r, message := s!"an annotation form that the rules don't model yet: {why}" }
  let locals := enclosingLocals ns scopes
  let scope := bindingMap (scopeBindings stmts)
  let globals : Std.HashSet String := ns.foldl (fun s n => match n with
    | .stmt (.Global _ xs) | .stmt (.Nonlocal _ xs) => xs.val.foldl (fun s x => s.insert x.val) s
    | _ => s) {}
  let size := p.modules.fold (fun n _ mi => n + mi.nodes.size) 0
  let totalNames := p.modules.fold (fun s _ mi => s + mi.scope.size) 0
  -- Each step of `typeTarget` follows one name or attribute; each alias is followed once.
  let tfuel := 2 * (totalNames + size) + 2
  -- Each alias takes two steps: its name, then its value.
  let aliasFuel := 2 * totalNames + 2
  let mut kinds : KindMemo := {}
  let mut problems : ProblemMemo := {}
  -- The function and class bodies that are open at a node, innermost last: whether each is a
  -- function's, its range, and whether it is a TypedDict's in every world. Each scope is pushed
  -- and popped once.
  let mut opened : Array (Bool × SourceRange × Bool) := #[]
  let mut out : Array Rejection := #[]
  for (n, loc) in ns.zip locals do
    let r := match n with
      | .stmt s => s.ann
      | .expr e => e.ann
    for _ in [0:opened.size] do
      if opened.back?.any fun (_, s, _) => s.stop.byteIdx ≤ r.start.byteIdx then opened := opened.pop
    let inClass := opened.any (!·.1)
    let inFunction := opened.back?.any (·.1)
    let inTypedDict := opened.back?.any (·.2.2)
    let anns : Array (expr SourceRange × Bool) := match n with
      | .stmt (.AnnAssign _ _ a _ _) => #[(a, inFunction)]
      | .stmt (.FunctionDef ..) | .stmt (.AsyncFunctionDef ..) => (annotations n).map (·, false)
      | _ => #[]
    match n with
    | .stmt (.FunctionDef _ _ _ body ..) | .stmt (.AsyncFunctionDef _ _ _ body ..) =>
      if let some b := blockRange? body.val then opened := opened.push (true, b, false)
    | .stmt (.ClassDef cr _ _ _ body ..) =>
      let typedDict := match p.classes.get? s!"{m}:{cr.start.byteIdx}" with
        | some c => isTypedDictClass p c.key
        | none => false
      if let some b := blockRange? body.val then opened := opened.push (false, b, typedDict)
    | _ => pure ()
    -- Why the name `nm`, read by an annotation at `pos`, doesn't stand for its single binding, if
    -- it doesn't. CPython renames a private name in code inside a class (`mangled`), not in a
    -- string.
    let nameProblem (nm : String) (pos : Nat) (deferred mangled : Bool) : Option String :=
      if mangled && inClass && isPrivateName nm then
        some "a private name, which CPython renames inside a class"
      else if loc.contains nm then some "an enclosing function or class scope binds it"
      else if globals.contains nm then some "a global or nonlocal statement declares it"
      else match scope.get? nm with
        | some #[b] =>
          if deferred then
            if boundAtTopLevel stmts b then none
            else some "the module binds it under a compound statement"
          else if boundBefore stmts b pos then none
          else some "the module binds it after the annotation, or under a compound statement"
        | some _ => some "the module binds it more than once"
        | none => if allBuiltinsSet.contains nm then none else some "nothing binds it"
    for (a, deferred) in anns do
      -- The names and attributes that this rule already rejects, by their start.
      let mut rejected : Std.HashSet Nat := {}
      for x in walkExpr #[] a do
        match x with
        | .expr (.Name r name _) =>
          if let some why := nameProblem name.val a.ann.start.byteIdx deferred true then
            out := out.push (rej r s!"the annotation name {name.val}: {why}")
            rejected := rejected.insert r.start.byteIdx
        | .expr e@(.Attribute r _ y _) =>
          if inClass && isPrivateName y.val then
            out := out.push (rej r s!"the annotation member {y.val}: a private name, which CPython renames inside a class")
            rejected := rejected.insert r.start.byteIdx
          else if let some why := memberProblem p m e then
            out := out.push (rej r s!"the annotation member {chainText e}: {why}")
            rejected := rejected.insert r.start.byteIdx
        | _ => pure ()
      let (eval, kinds') := (annotationEvalProblems p m a).run kinds
      kinds := kinds'
      for (r, why, raises, inner) in eval do
        let why := match inner with
          | some a => s!"the alias {a}: {why}"
          | none => why
        out := out.push <| if raises then
            rej r (if deferred then s!"an annotation that CPython 3.12 would fail to evaluate: {why}"
              else s!"an annotation that CPython 3.12 can't evaluate: {why}")
          else notYet r why
      -- The syntactic rule already rejects an annotation that isn't a type expression.
      let syntaxOk := isTypeAnnotation false false a
      -- An item of a TypedDict may have `Required[...]` or `NotRequired[...]` at its top, also
      -- inside `Annotated`'s first argument or `ReadOnly[...]`, at most four levels down: the start
      -- of that head.
      let isItem := inTypedDict && match n with
        | .stmt (.AnnAssign ..) => true
        | _ => false
      let mut itemHead : Option Nat := none
      let mut wrapped : Option (expr SourceRange) := if isItem then some a else none
      for _ in [0:4] do
        let some (.Subscript _ v i _) := wrapped | break
        wrapped := none
        match typeTarget p tfuel m (.inr v), v with
        | .typing "Required", _ | .typing "NotRequired", _ => itemHead := some v.ann.start.byteIdx
        | .typing "Annotated", _ => wrapped := match i with
          | .Tuple _ es _ => es.val[0]?
          | i => some i
        | _, .Name _ ⟨_, "ReadOnly"⟩ _ | _, .Attribute _ _ ⟨_, "ReadOnly"⟩ _ => wrapped := some i
        | _, _ => pure ()
      let report (r : SourceRange) (pp : PartProblem) : Rejection :=
        if pp.1 then rej r s!"an annotation that isn't a type: {pp.2}" else notYet r pp.2
      -- Where CPython 3.12 can't evaluate the annotation, it is rejected by design already, so a
      -- part there that is no type gets no second rejection, e.g. `Optional` in `List[Optional]`.
      let raising : Array SourceRange := eval.filterMap fun (r, _, raises, _) => if raises then some r else none
      let covered (pp : PartProblem) (r : SourceRange) : Bool := pp.1 && raising.any fun q =>
        q.start.byteIdx ≤ r.start.byteIdx && r.stop.byteIdx ≤ q.stop.byteIdx
      for part in annParts p m tfuel false a do
        match part with
        | .leaf e head fromString =>
          if fromString then
            -- A string's names are deferred, and CPython doesn't rename them.
            let lexical := ((chainRoot? e).bind fun (nm, _) => nameProblem nm 0 true false) <|>
              chainMemberProblem p m e
            match lexical with
            | some why => out := out.push (rej e.ann s!"the annotation name {chainText e}: {why}")
            | none =>
              let (pp, problems') := (leafProblem p tfuel m aliasFuel m e head true).run problems
              problems := problems'
              if let some pp := pp then
                unless covered pp e.ann do out := out.push (report e.ann pp)
          else if !((chainRoot? e).any fun (_, r) => rejected.contains r.start.byteIdx) &&
              !rejected.contains e.ann.start.byteIdx &&
              !(head && itemHead == some e.ann.start.byteIdx) then
            let (pp, problems') := (leafProblem p tfuel m aliasFuel m e head false).run problems
            problems := problems'
            if let some pp := pp then
              unless covered pp e.ann do out := out.push (report e.ann pp)
        | .literalArg x =>
          if syntaxOk && !isLiteralValue x then
            out := out.push (rej x.ann "a Literal argument other than a str, int, bool or None constant")
        | .value x =>
          if syntaxOk then
            if let some pp := metadataProblem p tfuel m x then out := out.push (rej x.ann pp.2)
        | .other x =>
          if syntaxOk then
            out := out.push (match x with
              | .Constant _ (.ConString _ s) _ =>
                notYet x.ann s!"the string {s.val}, which isn't a dotted name"
              | _ => rej x.ann "a value that isn't a type expression, in a type position")
  return out

end

end StrataPython.Admission
