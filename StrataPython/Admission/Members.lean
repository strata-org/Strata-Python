/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Builtins
public import StrataPython.Admission.Names
public import StrataPython.Admission.Classes

/-! # The member rules: attributes and calls of builtin values, classes and functions

A read `x.n` of an attribute that isn't a dunder, on a receiver that isn't a module, is admitted
only if the list (`Admission/Builtins.lean`) holds what it may read:

- On a receiver whose builtin type the syntax shows (`valueTypeWith`), e.g. a literal, a display,
  `list(…)`, or a name that its scope binds once to one of these, `n` must be a member of that
  type that the list holds at its owner.
- On a receiver whose type the syntax doesn't show, every type of the program's type set that has
  `n` must have it at an owner that the list holds. A plain read or a `getattr(o, "n")` of an `n`
  that no type of the set, no program class and no class of the PySpec models has raises
  AttributeError, as PyLate v0 models it, and is admitted, except in a program with a computed
  `getattr` or `setattr` (below) and in a module that a value that a model gives may reach: a model
  lists the methods and class attributes of its library's classes, not the attributes that the
  library sets on an instance, so such a value may have `n`. A builtin value that outside code
  passes to a root function has no instance attribute but those that the table of types lists for
  its class (docs/PythonToDyn.md §6.10, *Outside code*). A program with a root function whose
  parameter's annotation admits a builtin type that the set lacks, e.g. `x: object`
  (`closedAnnotation`), gets the same rejection, as an extra one that the claim doesn't rest on.
- `getattr(o, "n", d)` and `hasattr(o, "n")` raise no AttributeError: they keep CPython's
  meaning, the default or the attribute's value, and False or True, and are admitted whether or
  not the receiver has `n`, as long as the list holds `n` where a type of the set has it.
- On a program class `K`, `n` must name a binding of a class of `K`'s MRO, or a member that the
  list holds of a builtin class there; `K.mro` is rejected. A program function has no attribute
  that the rules admit. A method's first parameter is a receiver whose type the syntax doesn't
  show: a call through the class, e.g. `C.m(1.5)`, may pass it any value.

In a program that accesses an attribute by a computed name, i.e. with a `getattr`, `hasattr` or
`setattr` whose name isn't a string literal, what the member rules claim about each access by a
computed name, about the values that a computed read gives and the objects that a computed write
changes, and about the reads, calls and writes that follow, e.g. `c.replace()` on the code object of
`getattr(f, "__co" + "de__")` or `k.m()` after `setattr(k, "m" + "", g)`, rests on
`computed-attribute-name`, which the verdict lists as unchecked in every module. A program with such
a `getattr` or `setattr` also gets an extra rejection: a plain read, or a `getattr` with a literal
name and no default, of a name that no type of the program's type set and no program class has. A
computed `hasattr` doesn't add it, since it gives only a bool and writes no attribute.

A dunder may be read only on a program class, or on an instance of one that the syntax shows, when
a class body of each MRO binds it before any class outside the program does, e.g. not `D.__len__`
for `class D(list)`, nor a dataclass's generated `__init__`; on `super()` in a program method; and
on a module or a library object, which other rules decide. It may not be read on a method's first
parameter. A call of an admitted builtin function or class, of a function of `sys` or `json`, or
of a method of a builtin value or class that the syntax shows, must bind one of the forms that the
list gives it. A call through the class passes the receiver first, `str.join(", ", xs)`, unless
the method is a class or static method, `dict.fromkeys(keys)`. A data attribute, e.g.
`range.start`, isn't called.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange Ann)
open StrataPython (stmt expr keyword)

public section

/-- What the member rules know about the whole program. -/
structure MemberFacts where
  /-- The program's type set (`baseTypeSet`), with the types of `conditionalTypes` whose condition
  holds. -/
  types : Std.HashSet String
  /-- The attribute names that a program object or class may have: the names that a class body
  binds, its `__slots__` entries, the annotated fields of a dataclass, inherited ones included,
  each as CPython names it in the class (`mangle`), and every name that the program writes as an
  attribute, also by `setattr(o, "n", v)`; and the names that a class of the PySpec models
  declares, which a value that a model gives may have. -/
  had : Std.HashSet String
  /-- Whether the program writes an attribute by a computed name, e.g. `setattr(o, n, v)`. -/
  computedSetattr : Bool
  /-- Whether the program reads an attribute by a computed name, e.g. `getattr(o, n)` or
  `getattr(o, n, d)`, which may give a value of any type, also one that the set lacks. -/
  computedGetattr : Bool
  /-- Whether a value that a PySpec model gives may reach the module whose members the rules
  check. Its library object may have attributes that the model doesn't declare. -/
  modelValue : Bool := false
  /-- Whether a root function has a parameter whose annotation admits a builtin type that the set
  lacks (`closedAnnotation`), e.g. `object`, `Any` or a bare `list`. The member rules then reject a
  read of a name that no type has, as an extra rejection: the trusted assumption about outside code
  (docs/PythonToDyn.md §6.10, *Outside code*) excludes such values. -/
  outsideValue : Bool := false
  deriving Inhabited

/-- The type of a value, as far as the member rules know it: a builtin type, by its key in
`cpythonInventory`, one of several builtin types, or a program class, by its key, whose instance
the value is. -/
inductive ValueType where
  | builtin (t : String)
  | builtins (ts : List String)
  | inst (key : String)
  deriving BEq, Inhabited

/-- The type of a constant. -/
def constantType : StrataPython.constant SourceRange → String
  | .ConTrue .. | .ConFalse .. => "bool"
  | .ConPos .. | .ConNeg .. => "int"
  | .ConString .. | .ConStringCp .. => "str"
  | .ConFloat .. => "float"
  | .ConComplex .. => "complex"
  | .ConNone .. => "NoneType"
  | .ConEllipsis .. => "ellipsis"
  | .ConBytes .. => "bytes"

/-- The builtin classes whose call gives an instance of exactly that class: the collections,
`str`, `frozenset`, `range`, the lazy builtins but `reversed`, `property`, `classmethod`,
`staticmethod`, and the exception classes but `OSError`, whose call gives the subclass that its
`errno` argument names, e.g. `OSError(2, "x")` a `FileNotFoundError`. `str(o)` may give an
instance of a subclass of `str`, which can't override `str`'s names (`checkClasses`). -/
def exactConstructors : Std.HashSet String :=
  (["list", "tuple", "set", "dict", "str", "frozenset", "range", "enumerate", "zip", "map",
    "filter", "property", "classmethod", "staticmethod"] ++
    builtinExceptions.filter (· != "OSError")).foldl (·.insert ·) {}

/-- The type of the value of `e` in module `m`, by its syntax alone: a literal, a display, a
comprehension, an f-string, a `lambda`, `type(x)`, or a call of a class of `exactConstructors` or
of a program class, whose instance it is. A program TypedDict class gives a `dict`. `callee` is
what the callee of a call resolves to (`resolveExprM`). -/
def valueTypeWith (p : ProgramInfo) (callee : BaseRef) : expr SourceRange → Option ValueType
  | .Constant _ k _ => some (.builtin (constantType k))
  | .List .. | .ListComp .. => some (.builtin "list")
  | .Tuple .. => some (.builtin "tuple")
  | .Dict .. | .DictComp .. => some (.builtin "dict")
  | .Set .. | .SetComp .. => some (.builtin "set")
  | .JoinedStr .. => some (.builtin "str")
  | .GeneratorExp .. => some (.builtin "generator")
  | .Lambda .. => some (.builtin "function")
  | .Call _ _ args kws =>
    match callee with
    | .builtin n =>
      if n == "type" then
        if args.val.size == 1 && kws.val.isEmpty && !(args.val.any (· matches .Starred ..)) then
          some (.builtin "type")
        else none
      else if exactConstructors.contains n then some (.builtin n) else none
    | .cls key => match p.worlds[key]? with
      | some (.worlds ws) =>
        if !ws.isEmpty && ws.all (·.typedDict) then some (.builtin "dict")
        else if ws.all (!·.typedDict) then some (.inst key) else none
      | _ => none
    | _ => none
  | _ => none

/-- A scope that a name read may resolve in, for `boundOnceReads`: its range, the part of it that
the enclosing scope evaluates (a comprehension's first iterable), whether it is a class body, and
for each name it binds, the value of its single assignment `x = v`, if that is its only binding. -/
private structure OnceScope where
  range : SourceRange
  outside : Option SourceRange := none
  isClass : Bool := false
  once : Std.HashMap String (Option (expr SourceRange))

/-- The names of a scope's bindings `bs`, each with the value of its single assignment if that is
its only binding, leaving out `out`. -/
private def onceMap (bs : Array Binding) (out : Std.HashSet String) :
    Std.HashMap String (Option (expr SourceRange)) :=
  (bindingMap bs).fold (fun m x bs => if out.contains x then m else
    m.insert x (match bs with
      | #[{ source := .assign v, .. }] => some v
      | _ => none)) {}

/-- The scope that a node opens, for `boundOnceReads`, with a function's or class's names read
from `table`, the `scopeTable` of the node's module. A name that a nested scope declares
`nonlocal` (`nonlocals`) may change behind the scope's back, so it counts as bound twice. -/
private def onceScope? (table : ScopeTable) (nonlocals : Std.HashSet String) :
    Node → Option OnceScope
  | .stmt (.FunctionDef _ _ args body ..) | .stmt (.AsyncFunctionDef _ _ args body ..) =>
    (blockRange? body.val).map fun range =>
      let s := table.names body.val
      let once := onceMap (s.bindings ++ paramBindings args) s.outside
      { range, once := nonlocals.fold (fun m x => if m.contains x then m.insert x none else m) once }
  | .stmt (.ClassDef _ _ _ _ body ..) =>
    (blockRange? body.val).map fun range =>
      { range, isClass := true, once := onceMap (table.names body.val).bindings {} }
  | .expr (.Lambda _ args body) =>
    some { range := body.ann, once := onceMap (paramBindings args) {} }
  | .expr (.ListComp r _ gens) | .expr (.SetComp r _ gens) | .expr (.DictComp r _ _ gens)
  | .expr (.GeneratorExp r _ gens) =>
    let outside := match (gens.val[0]? : Option (StrataPython.comprehension SourceRange)) with
      | some (.mk_comprehension _ _ it _ _) => some it.ann
      | none => none
    some { range := r, outside, once := gens.val.foldl (fun m g => match g with
      | .mk_comprehension _ t _ _ _ => (walkExpr #[] t).foldl (fun m n => match n with
        | .expr (.Name _ x (.Store _)) => m.insert x.val none
        | _ => m) m) {} }
  | _ => none

/-- The value that each read of a name in module `mi` denotes, by the read's start, when the
innermost scope that binds the name (a class scope only for its own body, the module scope last)
binds it once, by an assignment, and no `global` or `nonlocal` statement writes it: the module's
names that a function writes through `global` (`ModuleInfo.globalStores`), and the names that a
nested scope declares `nonlocal`, count as bound twice. A read in a class body of a name that the
module also binds gets no value, since it may get the module's binding. One pass over the nodes,
with a stack of the open scopes. -/
def boundOnceReads (mi : ModuleInfo) : Std.HashMap Nat (expr SourceRange) := Id.run do
  let nonlocals : Std.HashSet String := mi.nodes.foldl (fun s n => match n with
    | .stmt (.Nonlocal _ xs) => xs.val.foldl (fun s x => s.insert x.val) s
    | _ => s) {}
  let moduleOnce : Std.HashMap String (Option (expr SourceRange)) :=
    mi.scope.fold (fun m x bs => m.insert x (if mi.globalStores.contains x then none
      else match bs with
        | #[{ source := .assign v, .. }] => some v
        | _ => none)) {}
  let mut stack : Array OnceScope := #[]
  let mut out : Std.HashMap Nat (expr SourceRange) := {}
  for n in mi.nodes do
    let r := match n with
      | .stmt s => s.ann
      | .expr e => e.ann
    for _ in [0:stack.size] do
      if stack.back?.any fun s => s.range.stop.byteIdx ≤ r.start.byteIdx then
        stack := stack.pop
      else break
    if let .expr (.Name nr x ctx) := n then
      if !isWrite ctx then
        let inner := stack.filter fun s => within nr s.range && !(s.outside.any (within nr ·))
        -- A class scope is seen only by the class's own body.
        let visible := inner.toList.reverse.zipIdx.filter fun (s, i) => !s.isClass || i == 0
        -- A read in a class body before the class's own binding gets the module's (`nameReads`),
        -- so a name that both bind has no single value there.
        let found := match visible.find? (·.1.once.contains x.val) with
          | some (s, _) => if s.isClass && moduleOnce.contains x.val then some none else s.once.get? x.val
          | none => moduleOnce.get? x.val
        if let some (some v) := found then out := out.insert nr.start.byteIdx v
    if let some s := onceScope? mi.scopes nonlocals n then stack := stack.push s
  return out

/-- How a read of an attribute is written: plainly, as `o.n` (`.plain`), or through
`getattr(o, "n")` (`.getattr`), `getattr(o, "n", d)` (`.getattrDefault`) or `hasattr(o, "n")`
(`.hasattr`). -/
inductive ReadForm where
  | plain
  | getattr
  | getattrDefault
  | hasattr
  deriving BEq, Inhabited

/-- The form of each read that a call of `getattr` or `hasattr` with a literal name makes, by the
call's range (`attrAccessNode?`). -/
def readForms (ns : Array Node) : Std.HashMap (Nat × Nat) ReadForm :=
  ns.foldl (fun m n => match n with
    | .expr e@(.Call r ..) => match attrCall? e, attrAccessNode? e with
      | some ac, some _ =>
        let form := if ac.builtin == "hasattr" then ReadForm.hasattr
          else if ac.kind == .readOrDefault then .getattrDefault else .getattr
        m.insert (r.start.byteIdx, r.stop.byteIdx) form
      | _, _ => m
    | _ => m) {}

/-- The classes of a module's nodes whose bodies no other class body holds, with those bodies'
ranges, sorted by start, for `enclosingClass?`. A class statement in a class body is rejected
(`nested-class`), so the classes of an admitted module are all here. -/
private def classBodiesOf (ns : Array Node) : Array (String × SourceRange) :=
  let all := ns.filterMap fun
    | .stmt (.ClassDef _ n _ _ body ..) => (blockRange? body.val).map (n.val, ·)
    | _ => none
  let outer := outermost (all.map (·.2))
  let starts : Std.HashSet Nat := outer.foldl (·.insert ·.start.byteIdx) {}
  sortArray (all.filter (starts.contains ·.2.start.byteIdx)) (·.2.start.byteIdx < ·.2.start.byteIdx)

/-- The name of the class among `classes` (`classBodiesOf`) whose body holds `r`, by binary
search. CPython renames a private name `__x` read there. -/
private def enclosingClass? (classes : Array (String × SourceRange)) (r : SourceRange) :
    Option String :=
  go 0 classes.size
where
  /-- The last class in `[lo, hi)` whose body starts at or before `r`, if its body holds `r`. -/
  go (lo hi : Nat) : Option String :=
    if _h : lo < hi then
      let mid := (lo + hi) / 2
      match classes[mid]? with
      | some (n, b) =>
        if b.start.byteIdx ≤ r.start.byteIdx then
          if _h1 : hi - lo = 1 then (if within r b then some n else none) else go mid hi
        else go lo mid
      | none => none
    else none
  termination_by hi - lo
  decreasing_by all_goals omega

/-- The name that CPython reads for the attribute `a` at `r`: a private name `__x` inside a class
`K`'s body is `_K__x` (`mangle`). -/
private def mangledRead (classes : Array (String × SourceRange)) (r : SourceRange) (a : String) :
    String :=
  if !isPrivateName a then a
  else match enclosingClass? classes r with
    | some k => mangle k a
    | none => a

/-- Whether program class `key` is no `TypedDict` in any world and no program class of its MROs has
a base from `typing`, e.g. `TypedDict` or `Protocol`, or one that the rules don't resolve. A class
whose worlds the rules don't know counts as one with such a base. -/
def noTypingBase (p : ProgramInfo) (key : String) : Bool :=
  let fromTyping : BaseRef → Bool
    | .member "typing" _ | .unresolved | .oneOf _ => true
    | _ => false
  match p.worlds[key]? with
  | some (.worlds ws) => ws.all fun w => !w.typedDict && w.mro.all fun k =>
    (p.classes.get? k).all fun ci => ci.bases.all fun
      | .oneOf cs => !cs.any fromTyping
      | b => !fromTyping b
  | _ => false

/-- Whether each builtin value that a value of annotation `e` of module `m` holds, at any depth, has
a type of `types`, when outside code gives it (docs/PythonToDyn.md §6.10, *Outside code*): a builtin
class that holds no other values, e.g. `int` or `str`, `None`, a `Literal` of constants, a program
class with no base from `typing`, also through its program bases, and that is no `TypedDict`, whose
instances outside code gets only from the program (`noTypingBase`), and
`list`, `set`, `frozenset`, `dict`, `tuple`, `Optional`, `Union`, `|` and `Annotated` of such
annotations. Any other annotation, e.g. `object`, `Any`, `type`, a bare `list`, a `TypedDict` or
a `Protocol`, admits a value of another builtin type, and so does an annotation deeper than
`depth`. `fuel` bounds the resolution of names (`resolveExprM`). The resolutions share the memo
of the state, so that a chain of aliases is followed once for all the annotations that a caller
checks with one memo. -/
def closedAnnotationM (p : ProgramInfo) (types : Std.HashSet String) (m : String) (fuel : Nat) :
    Nat → expr SourceRange → StateM ResolveMemo Bool
  | 0, _ => pure false
  | depth + 1, e => do
    let closed := closedAnnotationM p types m fuel depth
    match e with
    | .Constant _ (.ConNone _) _ => pure true
    | .BinOp _ l (.BitOr _) r => pure ((← closed l) && (← closed r))
    | .Subscript _ v i _ =>
      let args : Array (expr SourceRange) := match i with
        | .Tuple _ elts _ => elts.val
        | x => #[x]
      match ← resolveExprM p fuel m {} v with
      | .builtin "list" | .builtin "set" | .builtin "frozenset" | .builtin "dict"
      | .builtin "tuple" | .member "typing" "List" | .member "typing" "Set"
      | .member "typing" "FrozenSet" | .member "typing" "Dict" | .member "typing" "Tuple"
      | .member "typing" "Optional" | .member "typing" "Union" =>
        args.allM fun a => if a matches .Constant _ (.ConEllipsis _) _ then pure true else closed a
      | .member "typing" "Literal" => pure (args.all (· matches .Constant ..))
      | .member "typing" "Annotated" => match args[0]? with
        | some a => closed a
        | none => pure false
      | _ => pure false
    | _ => match ← resolveExprM p fuel m {} e with
      | .builtin t =>
        pure (["int", "float", "complex", "bool", "str", "bytes"].contains t && types.contains t)
      | .cls key => pure (noTypingBase p key)
      | _ => pure false

/-- `closedAnnotationM` with a memo of its own. -/
def closedAnnotation (p : ProgramInfo) (types : Std.HashSet String) (m : String) (fuel : Nat)
    (depth : Nat) (e : expr SourceRange) : Bool :=
  (closedAnnotationM p types m fuel depth e).run' {}

/-- Whether a function that statements `ss` of a module define at the module's top level, also
inside a top-level `if`, `try`, `for`, `while`, `with` or `match` block at any depth, but not inside
a function or class body, takes parameters for which `isOpen` holds. `fuel` bounds the depth; when
it runs out, the answer is yes. -/
def someModuleFunction (isOpen : arguments SourceRange → Bool) :
    Nat → Array (stmt SourceRange) → Bool
  | 0, _ => true
  | fuel + 1, ss =>
    let inner := someModuleFunction isOpen fuel
    ss.any fun
    | .FunctionDef _ _ args .. | .AsyncFunctionDef _ _ args .. => isOpen args
    | .If _ _ body orelse | .While _ _ body orelse | .For _ _ _ body orelse _
    | .AsyncFor _ _ _ body orelse _ => inner body.val || inner orelse.val
    | .With _ _ body _ | .AsyncWith _ _ body _ => inner body.val
    | .Try _ body handlers orelse final | .TryStar _ body handlers orelse final =>
      inner body.val || inner orelse.val || inner final.val || handlers.val.any fun
        | .ExceptHandler _ _ _ hb => inner hb.val
    | .Match _ _ cases => cases.val.any fun
      | .mk_match_case _ _ _ cb => inner cb.val
    | _ => false

/-- The facts of `MemberFacts` for the program's modules `infos`. `importErrors` says whether the
program may raise ImportError, `modelBytes` whether a model declares `bytes`, which may then be
a `bytearray` or a `memoryview` (`conditionalTypes`), and `modelMembers` the names that the classes
of the PySpec models declare. A class is a dataclass when a decorator
resolves to `dataclasses.dataclass`, also through an alias, as `classNames` reads it. -/
def memberFacts (p : ProgramInfo) (infos : Array ModuleInfo) (importErrors : Bool)
    (modelBytes : Bool := false) (modelMembers : List String := []) : MemberFacts :=
  let types : Std.HashSet String := (baseTypeSet ++ (if importErrors then ["ImportError"] else []) ++
    (if modelBytes then ["bytearray", "memoryview"] else [])).foldl (·.insert ·) {}
  let fuel := p.modules.fold (fun n _ mi => n + mi.nodes.size) 2
  let fromClasses : Std.HashSet String := p.classes.fold (fun s _ ci =>
    let s := ci.ownNames.fold (·.insert ·) s
    ((ci.slots.getD #[]).foldl (fun s (n, _) => s.insert (mangle ci.name n)) s)) {}
  let isDataclass (m : String) (decos : Array (expr SourceRange)) : Bool := decos.any fun d =>
    resolveExpr p fuel m {} (decoratorCallee d) matches .member "dataclasses" "dataclass"
  let had := infos.foldl (fun s mi =>
    let classes := classBodiesOf mi.nodes
    mi.nodes.foldl (fun s n => match n with
    | .expr (.Attribute r _ a ctx) => match ctx with
      | .Store _ => s.insert (mangledRead classes r a.val)
      | _ => s
    | .stmt (.ClassDef _ cn _ _ body decos _) =>
      if isDataclass mi.name decos.val then body.val.foldl (fun s st => match st with
        | .AnnAssign _ (.Name _ x _) _ _ _ => s.insert (mangle cn.val x.val)
        | _ => s) s
      else s
    | _ => s) s) (modelMembers.foldl (·.insert ·) fromClasses)
  let computedSetattr := infos.any fun mi => mi.nodes.any fun
    | .expr e@(.Call ..) => match attrCall? e with
      | some { kind := .write, name := none, .. } => true
      | _ => false
    | _ => false
  let computedGetattr := infos.any fun mi => mi.nodes.any fun
    | .expr e@(.Call ..) => match attrCall? e with
      | some { builtin := "getattr", name := none, .. } => true
      | _ => false
    | _ => false
  -- A root function is one that a module defines at its top level, also inside a block there, with
  -- an annotation on each positional parameter; outside code may call it with any value of each
  -- parameter's annotation.
  let annotation : arg SourceRange → Option (expr SourceRange) := fun | .mk_arg _ _ t _ => t.val
  -- Whether each parameter annotation of a function of the program is closed, by its range, all
  -- with one memo of resolutions.
  let closedAnnotations : Std.HashMap (String × Nat × Nat) Bool := Id.run do
    let mut memo : ResolveMemo := {}
    let mut out : Std.HashMap (String × Nat × Nat) Bool := {}
    for mi in infos do
      for n in mi.nodes do
        let args? := match n with
          | .stmt (.FunctionDef _ _ args ..) | .stmt (.AsyncFunctionDef _ _ args ..) => some args
          | _ => none
        let some (.mk_arguments _ posonly pos vararg kwonly _ kwarg _) := args? | continue
        for a in posonly.val ++ pos.val ++ vararg.val.toArray ++ kwonly.val ++ kwarg.val.toArray do
          if let some t := annotation a then
            let (c, memo') := (closedAnnotationM p types mi.name fuel 32 t).run memo
            memo := memo'
            out := out.insert (mi.name, t.ann.start.byteIdx, t.ann.stop.byteIdx) c
    return out
  let outsideValue := infos.any fun mi =>
    let closed (t : expr SourceRange) : Bool :=
      closedAnnotations.getD (mi.name, t.ann.start.byteIdx, t.ann.stop.byteIdx) false
    let isOpen : arguments SourceRange → Bool := fun
      | .mk_arguments _ posonly pos vararg kwonly _ kwarg _ =>
        let positional := posonly.val ++ pos.val
        positional.all (annotation · |>.isSome) &&
          (positional ++ kwonly.val ++ vararg.val.toArray ++ kwarg.val.toArray).any fun a =>
            !(annotation a).any closed
    someModuleFunction isOpen (mi.nodes.size + 1) mi.stmts
  { types, had, computedSetattr, computedGetattr, outsideValue }

/-- The owners `o.n` of the types of `f.types` that have attribute `n` at an owner `o` whose
`(o, n)` the list doesn't hold, sorted, without duplicates. -/
def unlistedOwners (f : MemberFacts) (n : String) : List String :=
  (((inventoryByName.get? n).getD []).filterMap fun (t, o) =>
    if f.types.contains t && !isListedMember o n then some s!"{o}.{n}" else none).mergeSort
      (· ≤ ·) |>.eraseDups

/-- Whether a type of `f.types` has attribute `n`. -/
def someTypeHas (f : MemberFacts) (n : String) : Bool :=
  ((inventoryByName.get? n).getD []).any (f.types.contains ·.1)

/-- The builtin classes of the MROs of the program class `key`, by their keys in
`cpythonInventory`, or `none` when its worlds aren't known. -/
def builtinBases (p : ProgramInfo) (key : String) : Option (List String) :=
  match p.worlds[key]? with
  | some (.worlds ws) => some ((ws.flatMap (·.mro)).filterMap fun c =>
      if c.startsWith "builtins." then some (c.drop "builtins.".length).toString else none).eraseDups
  | _ => none

/-- Why `K.n` is rejected, for the program class `key`: some world of its MROs has no class that
binds `n` (its body binds `n`, or a builtin class there has `n` at an owner that the list holds),
or has it at a builtin owner that the list doesn't hold. `none` when its worlds aren't known: the
class rules reject such a class. -/
def classReadProblem (p : ProgramInfo) (key n : String) : Option String :=
  match p.worlds[key]? with
  | some (.worlds ws) => ws.findSome? fun w =>
    let found := w.mro.findSome? fun c =>
      if c.startsWith "builtins." then
        (inventoryOwner? (c.drop "builtins.".length).toString n).map fun o => (some o, isListedMember o n)
      else if (p.classes.get? c).any (·.ownNames.contains n) then some (none, true)
      else none
    match found with
    | some (_, true) => none
    | some (o, false) => some s!"the list doesn't hold {o.getD "?"}.{n}"
    | none => some s!"no class of its MRO binds {n}"
  | _ => none

/-- The positional arguments of a call before its first starred one, whether it has a starred
one, and its keywords' names, `none` for a `**` (`CallSignature.binds`). A starred list or tuple
display without starred elements counts as its elements, and a `**` of a dict display whose keys
are string literals as those keywords, e.g. `f(*[a], **{"k": v})` as `f(a, k=v)`. -/
def callShape (args : Array (expr SourceRange)) (kws : Array (keyword SourceRange)) :
    Nat × Bool × List (Option String) :=
  let plain (e : expr SourceRange) : Bool := !(e matches .Starred ..)
  let spread : Array (Option (expr SourceRange)) := args.flatMap fun
    | .Starred _ (.List _ es _) _ | .Starred _ (.Tuple _ es _) _ =>
      if es.val.all plain then es.val.map some else #[none]
    | .Starred .. => #[none]
    | e => #[some e]
  let pos := (spread.toList.takeWhile (·.isSome)).length
  let names : List (Option String) := kws.toList.flatMap fun kw => match kw.arg.val, kw.value with
    | some k, _ => [some k.val]
    | none, .Dict _ keys _ =>
      let ks := keys.val.toList.map fun | .some_expr _ k => strLit? k | .missing_expr _ => none
      if ks.all (·.isSome) then ks else [none]
    | none, _ => [none]
  (pos, pos < spread.size, names)

/-- The rejections of module `mi` by the member rules, with the module's name context `c`
(`nameContext`) and the program's facts `f` (`memberFacts`). Every resolution of the module shares
one memo (`ResolveMemo`), so that a chain of aliases is followed once. `modelType locals e` gives
the builtin types that the value of `e`, the call of a model function, may have (`callTypes`): those
that the PySpec models declare, under their trusted assumptions, or, for a callable of the list of
stdlib members, its entry's results. The value is an instance of one of them, or of a library
subclass of one that overrides none of the members that the rules admit on it
(`model-element-types`). `modelDecided locals e` says whether the model rules resolve `e`, e.g. to
a model class, and so decide what a read on it gives (`model-names`). -/
def checkMembers (p : ProgramInfo) (c : NameContext) (mi : ModuleInfo) (f : MemberFacts)
    (modelType : Locals → expr SourceRange → Option (List String) := fun _ _ => none)
    (modelDecided : Locals → expr SourceRange → Bool := fun _ _ => false) :
    Array Rejection := Id.run do
  let m := mi.name
  let ns := mi.nodes
  let locals := enclosingLocals ns mi.scopes
  let fuel := p.modules.fold (fun n _ mi => n + mi.nodes.size) 2
  let once := boundOnceReads mi
  let forms := readForms ns
  let classes := classBodiesOf ns
  let rej rule r message : Rejection := { rule, module := m, message, range := r }
  -- The type of `e`'s own value, by its syntax or as the models declare it, and that of the value
  -- that a name bound once holds. The read's enclosing names hold those of the binding's scope,
  -- and maybe more, which only make the value's type unknown.
  let ownTypeM (loc : Locals) (e : expr SourceRange) :
      StateM ResolveMemo (Option ValueType) := do
    let callee ← match e with
      | .Call _ g _ _ => resolveExprM p fuel m loc g
      | _ => pure .unresolved
    pure ((valueTypeWith p callee e).orElse fun _ => (modelType loc e).map fun
      | [t] => .builtin t
      | ts => .builtins ts)
  let typeOfM (loc : Locals) (v : expr SourceRange) :
      StateM ResolveMemo (Option ValueType) := do
    match ← ownTypeM loc v with
    | some t => pure (some t)
    | none => match v with
      | .Name r _ _ => match once.get? r.start.byteIdx with
        | some e => ownTypeM loc e
        | none => pure none
      | _ => pure none
  let isCallee (r : SourceRange) : Bool := c.calleesAndDecorators.contains (r.start.byteIdx, r.stop.byteIdx)
  -- A call of a member of `sys` or `json` must bind one of the forms that the list admits.
  let memberCall (r : SourceRange) (path n : String) (pos : Nat) (starred : Bool)
      (kwNames : List (Option String)) : Array Rejection :=
    match stdlibCallableByKey.get? (path, n) with
    | some e =>
      if e.signatures.any (·.binds pos starred kwNames) then #[]
      else #[rej .unmodelledMember r s!"{path}.{n}(…) with arguments that none of its admitted forms takes"]
    | none => #[]
  let mut memo : ResolveMemo := {}
  let mut out : Array Rejection := #[]
  for (n, loc) in ns.zip locals do
    match n with
    | .expr (.Attribute r v a (.Load _)) =>
      if let some path := modulePath? c v then
        -- A member whose admitted forms are only some of CPython's is admitted only as a callee.
        if (stdlibCallableByKey.get? (path, a.val)).any (·.narrower) && !isCallee r then
          out := out.push (rej .unmodelledMember r s!"{path}.{a.val} other than as a callee: a call through another name may use a form that the list doesn't admit")
        continue
      let base := match v with
        | .Name _ x _ => x.val
        | _ => "…"
      let text := s!"{base}.{a.val}"
      let (ref, memo') := (resolveExprM p fuel m loc v).run memo
      memo := memo'
      let (vt, memo') := (typeOfM loc v).run memo
      memo := memo'
      if isDunder a.val then
        -- A dunder is read only on a program class, or on an instance of one that the syntax shows,
        -- e.g. `K().__len__()`, when a class body binds it first; on `super()` in a method; and on
        -- a module or a library object, which the module and model rules decide. The name rules
        -- reject the dunders that no receiver may have (`checkAttrRead`), and the class rules
        -- decide `__mro__`.
        if a.val == "__mro__" || (attrDenied a.val).isSome ||
            !admittedDunderMethods.contains a.val then continue
        let superInMethod := match v with
          | .Call _ (.Name sr ⟨_, "super"⟩ _) _ _ => c.zeroArgSupers.contains sr.start.byteIdx
          | _ => false
        -- On a program class `key`, or an instance of one, the first class of an MRO that is outside
        -- the program, e.g. `builtins.list`, if no program class body before it binds the dunder,
        -- or `?` when the worlds of `key` aren't known; `none` when a class body binds it first in
        -- every MRO.
        let notProgramOwner (key : String) : Option String := match p.worlds[key]? with
          | some (.worlds ws@(_ :: _)) => ws.findSome? fun w =>
            match w.mro.find? fun c =>
                !p.classes.contains c || (p.classes.get? c).any (·.ownNames.contains a.val) with
            | some c => if p.classes.contains c then none else some c
            | none => some "?"
          | _ => some "?"
        let reachesOther (key : String) : Array Rejection := match notProgramOwner key with
          | some "?" => #[rej .unmodelledDunder r s!"{text}, a dunder of a class whose MROs the rules don't know"]
          | some c =>
            let owner := (c.dropPrefix "builtins.").toString
            #[rej .unmodelledDunder r s!"{text}: no class body of the MRO binds {a.val} before {owner}"]
          | none => #[]
        match ref, vt with
        | .builtin b, _ =>
          out := out.push (rej .unmodelledDunder r s!"{text}, a dunder of the builtin {b}")
        | .oneOf cs, _ =>
          if !cs.all (· matches .cls _) then
            out := out.push (rej .unmodelledDunder r s!"{text}, a dunder of a receiver that may be other than a program class")
          else
            out := out ++ ((cs.filterMap fun | .cls k => some k | _ => none).toArray.flatMap reachesOther |>.extract 0 1)
        | _, some (.builtin t) =>
          out := out.push (rej .unmodelledDunder r s!"{text}, a dunder of a builtin {t} value")
        | _, some (.builtins ts) =>
          out := out.push (rej .unmodelledDunder r s!"{text}, a dunder of a builtin {" or ".intercalate ts} value")
        | .cls key, _ | _, some (.inst key) => out := out ++ reachesOther key
        | .member .., _ | .outside .., _ => pure ()
        | .unresolved, none =>
          if !superInMethod then
            out := out.push (rej .unmodelledDunder r s!"{text}, a dunder of a value whose type the syntax doesn't show")
        continue
      -- The name rules reject a by-design name on any receiver (`attrDenied`).
      if (attrDenied a.val).isSome then continue
      let name := mangledRead classes r a.val
      -- A read of a name that no type of the set, no program class and no model class has raises
      -- AttributeError, as PyLate v0 models it, and is admitted unless the program writes
      -- attributes by computed names, which may give an object the name, reads them by computed
      -- names, or a value that a model gives, which may have it, may reach the module. A program
      -- with a root function whose parameter's annotation admits a builtin type that the set lacks
      -- gets the rejection too, as an extra one (`MemberFacts.outsideValue`).
      -- `getattr` with a default and `hasattr` raise no AttributeError: they keep CPython's
      -- meaning, the default or the attribute's value, and False or True, and are admitted whether
      -- the receiver has the name or not.
      let absentName := !someTypeHas f name && !f.had.contains name
      let neverRaises := match forms.get? (r.start.byteIdx, r.stop.byteIdx) with
        | some .getattrDefault | some .hasattr => true
        | _ => false
      let raises : Array Rejection :=
        if neverRaises then #[]
        else if f.computedSetattr then
          #[rej .unmodelledMember r s!"{text}: no type and no program class has {name}, and the program writes attributes by computed names, which may give an object {name}"]
        else if f.computedGetattr then
          #[rej .unmodelledMember r s!"{text}: no type and no program class has {name}, and the program reads attributes by computed names, which may give a value of a type that has {name}"]
        -- The model rules decide a read on what they resolve, e.g. `C.extra` (`model-names`).
        else if f.modelValue && !modelDecided loc v && !(ref matches .member ..) then
          #[rej .unmodelledMember r s!"{text}: no type, no program class and no model class has {name}, and a value that a PySpec model gives may reach the module, whose library object may have {name}"]
        else if f.outsideValue && !modelDecided loc v && !(ref matches .member ..) then
          #[rej .unmodelledMember r s!"{text}: no type, no program class and no model class has {name}, and the annotation of a root function's parameter admits a builtin type that the set lacks"]
        else #[]
      -- The rejection of a read that the receiver's type doesn't have, for `why`.
      let lacks (why : String) : Array Rejection :=
        if neverRaises then #[]
        else if absentName then raises else #[rej .unmodelledMember r s!"{text}: {why}"]
      -- A class's attributes are its MRO's bindings; a function has none.
      let classKeys : Option (List String) := match ref with
        | .cls key => some [key]
        | .oneOf cs => if cs.all (· matches .cls _) then
            some (cs.filterMap fun | .cls k => some k | _ => none) else none
        | _ => none
      if let some keys := classKeys then
        if a.val == "mro" then
          out := out.push (rej .unmodelledMember r s!"{text}: the rules don't model a class's MRO as a value")
        else if let some why := keys.findSome? (classReadProblem p · name) then
          out := out ++ lacks why
        continue
      if let .builtin b := ref then
        if inventoryTypes.contains b then
          match inventoryOwner? b name with
          | some o =>
            if !isListedMember o name then
              out := out.push (rej .unmodelledMember r s!"{text}: the list doesn't hold {o}.{name}")
          | none => out := out ++ lacks s!"{b} has no attribute {name}"
        else
          out := out ++ lacks s!"the builtin {b} has no attribute that the rules admit"
        continue
      if let .Name _ x _ := v then
        if let .fn := receiverOf p m loc x.val then
          out := out ++ lacks "a program function has no attribute that the rules admit"
          continue
      match vt with
      | some (.builtin t) =>
        match inventoryOwner? t name with
        | some o =>
          if !isListedMember o name then
            out := out.push (rej .unmodelledMember r s!"{text}: the list doesn't hold {o}.{name}")
        | none => out := out ++ lacks s!"a {t} value has no attribute {name}"
      | some (.builtins ts) =>
        let owners := ts.map fun t => (t, inventoryOwner? t name)
        let unlisted := owners.filterMap fun (_, o?) => o?.bind fun o =>
          if isListedMember o name then none else some s!"{o}.{name}"
        if !unlisted.isEmpty then
          out := out.push (rej .unmodelledMember r s!"{text}: the list doesn't hold {", ".intercalate unlisted.eraseDups}")
        else if let some (t, _) := owners.find? (·.2.isNone) then
          out := out ++ lacks s!"a {t} value, which the value may be, has no attribute {name}"
      | some (.inst key) =>
        match builtinBases p key with
        | some bases =>
          let unlisted := bases.filterMap fun b => (inventoryOwner? b name).bind fun o =>
            if isListedMember o name then none else some s!"{o}.{name}"
          if !unlisted.isEmpty then
            out := out.push (rej .unmodelledMember r s!"{text}: the list doesn't hold {", ".intercalate unlisted}")
          else if absentName then out := out ++ raises
        | none => pure ()
      | none =>
        match unlistedOwners f name with
        | [] => if absentName then out := out ++ raises
        | os =>
          out := out.push (rej .unmodelledMember r
            s!"{text}: a value of the program may have {name} at {", ".intercalate (os.take 3)}, which the list doesn't hold")
    | .expr (.Call r fn args kws) =>
      let (pos, starred, kwNames) := callShape args.val kws.val
      -- `getattr(s, "split")(…)` calls `s.split`, so it gets the call-shape checks of `s.split(…)`.
      match calleeView fn with
      | .Name xr x _ =>
        -- A name that its scope binds by an import of a module's member: each member that it may
        -- denote there (`NameContext.mayImport`).
        let members := c.mayImport xr
        if !members.isEmpty then
          out := out ++ members.flatMap fun (path, y) => memberCall r path y pos starred kwNames
          continue
        if loc.contains x.val then continue
        if !allBuiltinsSet.contains x.val then continue
        -- The name rules decide these forms of `type`, `super` and `print`.
        if x.val == "super" || (x.val == "type" && (args.val.size != 1 || starred)) ||
            (x.val == "print" && kwNames.any (·.all (· == "file"))) then continue
        match callableByName.get? x.val with
        | some e =>
          if !e.signatures.any (·.binds pos starred kwNames) then
            out := out.push (rej .unmodelledBuiltin r s!"{x.val}(…) with arguments that none of its admitted forms takes")
        | none => pure ()
      | .Attribute _ v meth (.Load _) =>
        if let some path := modulePath? c v then
          out := out ++ memberCall r path meth.val pos starred kwNames
          continue
        let check (t : String) (throughClass : Bool) : Option Rejection :=
          (inventoryOwner? t meth.val).bind fun o =>
            if listedDataAttrs.contains (o, meth.val) then
              some (rej .unmodelledMember r s!"a call of {o}.{meth.val}, a data attribute")
            else (methodByKey.get? (o, meth.val)).bind fun e =>
              let ok := if throughClass && e.kind == .inst then
                  pos ≥ 1 && e.signature.binds (pos - 1) starred kwNames
                else e.signature.binds pos starred kwNames
              if ok then none
              else some (rej .unmodelledMember r s!"{o}.{meth.val}(…) with arguments that its signature doesn't take")
        let (ref, memo') := (resolveExprM p fuel m loc v).run memo
        memo := memo'
        match ref with
        | .builtin b =>
          if inventoryTypes.contains b then
            if let some x := check b true then out := out.push x
        | .unresolved =>
          let (vt, memo') := (typeOfM loc v).run memo
          memo := memo'
          match vt with
          | some (.builtin t) => if let some x := check t false then out := out.push x
          | some (.builtins ts) =>
            -- One rejection, for the first type whose method the call can't call so.
            if let some x := ts.findSome? (check · false) then out := out.push x
          | _ => pure ()
        | _ => pure ()
      | _ => pure ()
    | _ => pure ()
  return out

end

end StrataPython.Admission
