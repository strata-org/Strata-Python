/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Names
public import StrataPython.Admission.Classes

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
  /-- Anything that the rule doesn't follow, and why. -/
  | unfollowed (why : String)

/-- What the name (`.inl`) or the expression (`.inr`) read in the program module `m` denotes. It
follows aliases (`X = Y` and `X: T = Y`, bound once), the imports from program modules, and the
attributes of modules. Each step uses one unit of `fuel`; running out gives `unfollowed`. -/
def typeTarget (p : ProgramInfo) : Nat → String → String ⊕ expr SourceRange → TypeTarget
  | 0, _, _ => .unfollowed "a chain of aliases too long to follow"
  | fuel + 1, m, .inl n =>
    let scope := ((p.modules.get? m).map (·.scope)).getD {}
    match (scope.getD n #[]).toList with
    | [] => if (builtinGeneric? n).isSome then .builtin n else .unfollowed s!"{n}, which nothing binds"
    | [b] => match b.source with
      | .cls => .cls m n
      | .assign v => typeTarget p fuel m (.inr v)
      | .importMember "typing" x => .typing x
      | .importMember pm x =>
        if p.modules.contains s!"{pm}.{x}" then
          match p.imports.fromRead pm x with
          | .submodule => .module s!"{pm}.{x}"
          | .unknown => .unfollowed s!"{n}: {p.imports.unknownReason pm x}"
        -- A class of a PySpec model stays open here: the model table decides it.
        else if p.modules.contains pm then typeTarget p fuel pm (.inl x)
        else .unfollowed s!"{n}, imported from {pm}"
      | .importModule path => .module path
      | .fn | .other => .unfollowed s!"{n}, which isn't a class or an alias"
    | _ => .unfollowed s!"{n}, which the module binds more than once"
  | fuel + 1, m, .inr e => match e with
    | .Name _ x _ => typeTarget p fuel m (.inl x.val)
    | .Attribute _ v a _ => match typeTarget p fuel m (.inr v) with
      | .module "typing" => .typing a.val
      | .module q =>
        if p.modules.contains s!"{q}.{a.val}" then
          match p.imports.read m e.ann.start.byteIdx q a.val with
          | .submodule => .module s!"{q}.{a.val}"
          | .unknown => .unfollowed s!"{q}.{a.val}: {p.imports.unknownReason q a.val}"
        else if p.modules.contains q then typeTarget p fuel q (.inl a.val)
        else .unfollowed s!"{q}.{a.val}"
      | _ => .unfollowed s!"the attribute {a.val} of something other than a module"
    | e => .alias m e

/-- The class statement `k` of the top level of the program module `m`. -/
def classStmt? (p : ProgramInfo) (m k : String) : Option (stmt SourceRange) :=
  ((p.modules.get? m).map (·.stmts)).getD #[] |>.find? fun
    | .ClassDef _ n .. => n.val == k
    | _ => false

/-- Whether a class statement declares a generic: with PEP 695 type parameters, or with a base
that subscripts `Generic`. -/
def isUserGeneric : stmt SourceRange → Bool
  | .ClassDef _ _ bases _ _ _ tps =>
    !tps.val.isEmpty || bases.val.any fun
      | .Subscript _ (.Name _ g _) _ _ | .Subscript _ (.Attribute _ _ g _) _ _ => g.val == "Generic"
      | _ => false
  | _ => false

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

/-- Why a part of a stub's return type is open. -/
inductive OpenReason where
  | any
  | object
  | bareGeneric
  | unfollowed (why : String)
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
    let annotated := annotatedFields p m k.val
    (methodStores k.val body.val).filterMap (fun (x, r, isSelf, _) =>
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

/-- The program classes that derive from the class `k` of module `m`, directly or not, as
`(module, name)`, or `none` if the walk doesn't visit them all within `rounds?` rounds. Each class
is visited once, so `p.classes.size + 1` rounds, the default, suffice. -/
def subclassesOf (p : ProgramInfo) (m k : String) (rounds? : Option Nat := none) :
    Option (Array (String × String)) := Id.run do
  let mut out : Array (String × String) := #[]
  let mut work : Array (String × String) := #[(m, k)]
  let mut seen : Std.HashSet (String × String) := {(m, k)}
  for _ in [0:rounds?.getD (p.classes.size + 1)] do
    let some (cm, ck) := work.back? | break
    work := work.pop
    for sub in p.subclasses.getD s!"{cm}:{ck}" #[] do
      if !seen.contains sub then
        seen := seen.insert sub
        out := out.push sub
        work := work.push sub
  return if work.isEmpty then some out else none

/-- The open parts of the annotation `a` of a stub in the program module `m`. With `deep`, the
walk also enters the classes it reaches: their bases and fields. A string in a field annotation
that is a plain name, as in `next: Optional["Node"]`, is followed as that name. Each type
expression and each class is visited once, so a recursive class ends. -/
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
            let subs := subclassesOf p cm k
            if subs.isNone then
              out := out.push (part (.unfollowed s!"the subclasses of the class {k}, which the rule couldn't all visit"))
            for (sm, sk) in #[(cm, k)] ++ subs.getD #[] do
              if seenClasses.contains (sm, sk) then continue
              seenClasses := seenClasses.insert (sm, sk)
              if let some scs := classStmt? p sm sk then
                let (items, opens) := classWork p sm scs
                work := work ++ items
                out := out ++ opens
      | .alias am v => work := work.push { module := am, e := v, cls := it.cls }
      | .module q => out := out.push (part (.unfollowed s!"the module {q}"))
      | .unfollowed why => out := out.push (part (.unfollowed why))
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
              let subs := subclassesOf p cm k
              if subs.isNone then
                out := out.push (part (.unfollowed s!"the subclasses of the class {k}, which the rule couldn't all visit"))
              for (sm, sk) in #[(cm, k)] ++ subs.getD #[] do
                if seenClasses.contains (sm, sk) then continue
                seenClasses := seenClasses.insert (sm, sk)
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
              | .unfollowed why =>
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
  the rules don't follow (`unknown`). -/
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
import, or a submodule of one. -/
def annModule? (p : ProgramInfo) (m : String) : expr SourceRange → Option String
  | .Name _ v _ => match p.onlyBinding? m v.val with
    | some { source := .importModule path, .. } => some path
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

/-- A problem of an annotation: where it is, what it is, and whether CPython 3.12 raises on it
(`true`) or the rules only don't model it yet (`false`). -/
abbrev AnnProblem := SourceRange × String × Bool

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
are reported at the name that reads it.
`Literal[...]`'s arguments, and `Annotated`'s after the first, are values, which aren't checked.
`fuel` bounds the steps; running out gives `unknown`. -/
def annKind (p : ProgramInfo) (m : String) : Nat → expr SourceRange → AnnKind × Array AnnProblem
  | 0, _ => (.unknown, #[])
  | fuel + 1, e =>
    match e with
    | .Constant _ (.ConNone _) _ => (.none, #[])
    | .Constant _ (.ConString _ s) _ => (.str !(isNoExpression s.val), #[])
    | .Constant .. => (.notType, #[])
    | .Name r x _ => nameKind p m fuel x.val r
    | .Attribute r v y _ => match annModule? p m v with
      | some "typing" => (typingKind y.val, #[])
      | some path =>
        if !p.modules.contains path then (.unknown, #[])
        else if boundOnceAtTopLevel p path y.val then nameKind p path fuel y.val r
        else (.unknown, #[])
      | Option.none => (.unknown, #[])
    | .BinOp r l (.BitOr _) x =>
      let (kl, pl) := annKind p m fuel l
      let (kx, px) := annKind p m fuel x
      let ps := pl ++ px
      let err (why : String) : AnnKind × Array AnnProblem := (.unknown, ps.push (r, why, true))
      let notYet (why : String) : AnnKind × Array AnnProblem := (.unknown, ps.push (r, why, false))
      match kl.special?, kx.special? with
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
    | .Subscript r v i _ =>
      let args : Array (expr SourceRange) := match i with
        | .Tuple _ es _ => es.val
        | _ => #[i]
      let isTuple := match i with
        | .Tuple .. => true
        | _ => false
      -- The arguments' problems. A typing generic (`typing`) raises on a special form, except on
      -- a qualifier as `Annotated`'s first argument (`annotated`); a typing or a user generic
      -- (`strings`) raises on a string that is no expression.
      let argProblems (typing annotated strings : Bool) (as : Array (expr SourceRange)) :
          Array AnnProblem :=
        as.foldl (fun acc a =>
          match a with
          -- `Callable`'s parameter list, and `Tuple`'s `...`, are no types of their own.
          | .List .. | .Constant _ (.ConEllipsis _) _ => acc
          | a =>
            let (k, ps) := annKind p m fuel a
            let acc := acc ++ ps
            let special : Option String := match k with
              | .typingForm "Generic" => some "Generic"
              | .typingForm "Protocol" => some "Protocol"
              | k => if annotated && k.isQualifier then Option.none else k.special?
            match k, special with
            | .str false, _ =>
              if strings then acc.push (a.ann, "a string that is no expression, as an argument of a generic", true)
              else acc
            | _, some y =>
              if typing then acc.push (a.ann, s!"the special form {y} as an argument of a typing generic", true)
              else acc
            | _, _ => acc) #[]
      match annKind p m fuel v with
      | (.typingForm y, _) =>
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
                #[(r, s!"{y} with {args.size} type arguments{if isTuple && typingSingleArgument.contains y then ", as a tuple" else ""}", true)]
              else #[]
            | Option.none => #[]
          -- `Annotated`'s arguments after the first are values.
          let ps := ps ++ (if y == "Annotated" then argProblems true true true (args.extract 0 1)
            else argProblems true false true args)
          if y == "ClassVar" || y == "Final" then
            (.specialSub s!"{y}[...]", ps.push (r, s!"a subscript of {y}, which the rules don't model yet", false))
          else match typingGeneric? y with
            | some true => (.typingAlias, ps)
            | some false => (.unknown, ps.push (r, s!"a subscript of {y}, which isn't generic", true))
            | Option.none => (.unknown, ps.push (r, s!"a subscript of {y}, which the rules don't model yet", false))
      | (.builtinClass x, _) =>
        if builtinGeneric? x == some true then
          let arity := match x with
            | "dict" => (2, 2)
            | "tuple" => (1, 1000000)
            | _ => (1, 1)
          let ps := if args.size < arity.1 || args.size > arity.2 then
              #[(r, s!"{x} with {args.size} type arguments", false)] else #[]
          (.builtinAlias, ps ++ argProblems false false false args)
        else (.unknown, #[(r, s!"a subscript of {x}, which isn't generic", true)])
      | (.cls .typingAlias, _) => (.typingAlias, argProblems false false true args)
      | (.cls .builtinAlias, _) => (.builtinAlias, argProblems false false false args)
      | (.cls .raises, _) => (.unknown, #[(r, "a subscript of a class that isn't generic", true)])
      | (.cls .unknown, _) =>
        (.unknown, #[(r, "a subscript of a class that the rules don't model yet", false)])
      | (.notType, _) => (.unknown, #[(r, "a subscript of a value that isn't a type", true)])
      | (.typingAlias, _) | (.builtinAlias, _) | (.specialSub _, _) =>
        (.unknown, #[(r, "a subscript of a type that is already subscripted", true)])
      | (.none, _) | (.str _, _) | (.otherClass, _) =>
        (.unknown, #[(r, "a subscript of a value that isn't generic", true)])
      | (.unknown, _) => (.unknown, #[(r, "a subscript of something that the rules don't follow", false)])
    | _ => (.unknown, #[])

/-- What the name `x`, read at `r` in the program module `m`, denotes (`annKind`). -/
def nameKind (p : ProgramInfo) (m : String) : Nat → String → SourceRange → AnnKind × Array AnnProblem
  | 0, _, _ => (.unknown, #[])
  | fuel + 1, x, r =>
    let scope := ((p.modules.get? m).map (·.scope)).getD {}
    match scope.getD x #[] with
    | #[] =>
      if builtinGeneric? x == some true then (.builtinClass x, #[])
      else if builtinNonTypes.contains x then (.notType, #[])
      else if allBuiltinsSet.contains x then (.builtinClass x, #[])
      else (.unknown, #[])
    | #[b] => match b.source with
      | .importMember "typing" y => (typingKind y, #[])
      | .importMember pm y =>
        if p.modules.contains pm then nameKind p pm fuel y r else (.unknown, #[])
      | .importModule _ => (.notType, #[])
      | .assign v =>
        -- The alias's problems are reported where it is read.
        let (k, ps) := annKind p m fuel v
        (k, ps.map fun (_, why, raises) => (r, s!"the alias {x}: {why}", raises))
      | .cls =>
        match classStmt? p m x with
        | some cs =>
          (.cls (classSubscript cs (keepsClass p fuel m {}) (annKind p m fuel · |>.1)), #[])
        | Option.none => (.unknown, #[])
      | .fn => (.notType, #[])
      | _ => (.unknown, #[])
    | _ => (.unknown, #[])

end

/-- The problems of the annotation `a` of the program module `m` (`annKind`). -/
def annotationEvalProblems (p : ProgramInfo) (m : String) (a : expr SourceRange) :
    Array AnnProblem :=
  let size := p.modules.fold (fun n _ mi => n + mi.nodes.size) 0
  (annKind p m (4 * (size + (walkExpr #[] a).size) + 8) a).2

/-- The rejections of ANNO-1's rule until the pass checks its rules R1 to R7: each name that an
evaluated annotation reads is a builtin, or is bound exactly once in the module's scope, by a statement of the module
body that isn't a compound statement and ends before the annotation, and never deleted or stored
through `global` or `nonlocal`; and no function or class scope around the annotation binds it.
Each member of another program module that it reads is bound once at that module's top level
(`boundOnceAtTopLevel`).
Evaluated annotations are those of a function's parameters and return, and of an annotated
assignment outside a function's body. A string annotation isn't evaluated. Each evaluated
annotation must also evaluate in CPython 3.12 (`annotationEvalProblems`). `scopes` is the
module's `scopeTable`. -/
def checkAnnotationNames (p : ProgramInfo) (m : String) (stmts : Array (stmt SourceRange))
    (ns : Array Node) (scopes : ScopeTable := scopeTable ns) : Array Rejection := Id.run do
  let rej r message : Rejection := { rule := .annotations, module := m, message, range := r }
  let locals := enclosingLocals ns scopes
  let scope := bindingMap (scopeBindings stmts)
  let globals : Std.HashSet String := ns.foldl (fun s n => match n with
    | .stmt (.Global _ xs) | .stmt (.Nonlocal _ xs) => xs.val.foldl (fun s x => s.insert x.val) s
    | _ => s) {}
  let funcBodies := outermost <| ns.filterMap fun
    | .stmt (.FunctionDef _ _ _ body ..) | .stmt (.AsyncFunctionDef _ _ _ body ..) => blockRange? body.val
    | _ => none
  let mut out : Array Rejection := #[]
  for (n, loc) in ns.zip locals do
    let anns : Array (expr SourceRange) := match n with
      | .stmt (.AnnAssign r _ a _ _) => if withinAny funcBodies r then #[] else #[a]
      | .stmt (.FunctionDef ..) | .stmt (.AsyncFunctionDef ..) => annotations n
      | _ => #[]
    for a in anns do
      for x in walkExpr #[] a do
        match x with
        | .expr (.Name r name _) =>
          let nm := name.val
          let why : Option String :=
            if loc.contains nm then some "an enclosing function or class scope binds it"
            else if globals.contains nm then some "a global or nonlocal statement declares it"
            else match scope.get? nm with
              | some #[b] =>
                if boundBefore stmts b a.ann.start.byteIdx then none
                else some "the module binds it after the annotation, or under a compound statement"
              | some _ => some "the module binds it more than once"
              | none => if allBuiltinsSet.contains nm then none else some "nothing binds it"
          if let some why := why then
            out := out.push (rej r s!"the annotation name {nm}: {why}")
        | .expr e@(.Attribute r v y _) =>
          if let some path := annModule? p m v then
            if p.modules.contains path && (annModule? p m e).isNone &&
                !boundOnceAtTopLevel p path y.val then
              out := out.push (rej r s!"the annotation member {path}.{y.val}: {path} doesn't bind \
                it exactly once, outside compound statements")
        | _ => pure ()
      for (r, why, raises) in annotationEvalProblems p m a do
        out := out.push <| if raises then rej r s!"an annotation that CPython 3.12 can't evaluate: {why}"
          else { rule := .unmodelledMember, module := m, range := r,
                 message := s!"an annotation form that the rules don't model yet: {why}" }
  return out

end

end StrataPython.Admission
