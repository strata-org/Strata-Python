/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Lists
public import Std.Data.HashMap
public import Std.Data.HashSet
public import Lean.Data.PersistentHashSet

/-! # The admission pass's rules for objects, classes and bindings

PyHard gives each object a fixed set of attributes, each class a fixed place in the class graph,
and each class body a fixed set of names. These rules reject what breaks that, from the syntax.
Class bases resolve by default to nothing: a base is resolved only to a class statement of the
program, a builtin, or a member of a module that isn't the program's, through imports and
aliases bound once.

The searches over the class graph run with fuel. When the fuel runs out, the answer is the one
that rejects (the class may derive from `dict`), so a fuel that is too small only rejects more.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange Ann)
open StrataPython (stmt expr arguments arg alias keyword excepthandler)

public section

/-- A module of the program, as the class rules see it. -/
structure ModuleInfo where
  name : String
  /-- Whether the module is a package's `__init__`. -/
  isPackage : Bool
  stmts : Array (stmt SourceRange)
  nodes : Array Node
  /-- The module scope's bindings, by name. -/
  scope : Std.HashMap String (Array Binding)
  /-- The names of each function's and class's body (`scopeTable`). -/
  scopes : ScopeTable := scopeTable nodes

/-- What a class base resolves to. -/
inductive BaseRef where
  /-- A class statement of the program, by its key `module:name` (`module:start` if nested). -/
  | cls (key : String)
  /-- A builtin, by name. -/
  | builtin (name : String)
  /-- A member of a module that isn't the program's, e.g. `typing.Dict`. -/
  | member (module name : String)
  /-- Anything else. -/
  | unresolved
  deriving Inhabited

/-- A class statement of the program. -/
structure ClassInfo where
  key : String
  module : String
  name : String
  range : SourceRange
  bases : Array BaseRef
  /-- The names its own body binds, mangled. -/
  ownNames : Std.HashSet String
  /-- The names that its class statement binds, not mangled, with their ranges (`classNames`). -/
  bindings : Array (String × SourceRange)

/-- What the class rules know about the whole program. -/
structure ProgramInfo where
  modules : Std.HashMap String ModuleInfo
  classes : Std.HashMap String ClassInfo
  /-- What the program's imports load, to tell a submodule `p.q` from `p`'s attribute. -/
  imports : ImportFacts := {}

/-! ## Names -/

/-- `name` mangled in class `cls`: `__x` in class `_C` is `_C__x`. -/
def mangle (cls name : String) : String :=
  let stripped := cls.dropWhile (· == '_')
  if name.startsWith "__" && !name.endsWith "__" && !stripped.isEmpty then
    s!"_{stripped}{name}"
  else name

/-- A scope's bindings, by name. -/
def bindingMap (bs : Array Binding) : Std.HashMap String (Array Binding) :=
  bs.foldl (fun m b => m.alter b.name (·.getD #[] |>.push b)) {}

/-- The names of a function's parameters. -/
def paramNames : arguments SourceRange → Array String
  | .mk_arguments _ posonly ps vararg kwonly _ kwarg _ =>
    (posonly.val ++ ps.val ++ vararg.val.toArray ++ kwonly.val ++ kwarg.val.toArray).map
      fun | .mk_arg _ a _ _ => a.val

/-- The parameters of a function as bindings, each at its own range. -/
def paramBindings : arguments SourceRange → Array Binding
  | .mk_arguments _ posonly ps vararg kwonly _ kwarg _ =>
    (posonly.val ++ ps.val ++ vararg.val.toArray ++ kwonly.val ++ kwarg.val.toArray).map
      fun | .mk_arg r a _ _ => { name := a.val, range := r }

/-- The names that `global` or `nonlocal` declare in a body's own statements. -/
def declaredOutside (body : Array (stmt SourceRange)) : Std.HashSet String :=
  let ns := nodes body
  let inner := outermost (ns.filterMap innerScope?)
  ns.foldl (fun s n => match n with
    | .stmt (.Global r xs) | .stmt (.Nonlocal r xs) =>
      if withinAny inner r then s else xs.val.foldl (fun s x => s.insert x.val) s
    | _ => s) {}

/-- A function, class, `lambda` or comprehension scope that encloses some nodes: its body's range
and the names it binds. -/
structure LocalScope where
  range : SourceRange
  names : Std.HashSet String
  /-- A part of `range` that the enclosing scope evaluates: a comprehension's first iterable. -/
  outside : Option SourceRange := none

/-- Whether the scope `s` encloses the node at `r`. -/
def LocalScope.encloses (s : LocalScope) (r : SourceRange) : Bool :=
  within r s.range && match s.outside with
    | some o => !within r o
    | none => true

/-- The local scope of a node that opens one: a function's, class's or `lambda`'s body, or a
comprehension, whose targets it binds. CPython evaluates a comprehension's first iterable in the
enclosing scope. -/
def localScope? : Node → Option LocalScope
  | .stmt (.FunctionDef _ _ args body ..) | .stmt (.AsyncFunctionDef _ _ args body ..) =>
    match body.val[0]?, body.val.back? with
    | some first, some last =>
      let out := declaredOutside body.val
      let names := ((scopeBindings body.val (declaredLocal := true)).map (·.name) ++
        paramNames args).foldl
        (fun s n => if out.contains n then s else s.insert n) {}
      some { range := ⟨first.ann.start, last.ann.stop⟩, names }
    | _, _ => none
  | .stmt (.ClassDef _ _ _ _ body ..) =>
    match body.val[0]?, body.val.back? with
    | some first, some last =>
      some { range := ⟨first.ann.start, last.ann.stop⟩,
             names := (scopeBindings body.val).foldl (fun s b => s.insert b.name) {} }
    | _, _ => none
  | .expr (.Lambda _ args body) =>
    some { range := body.ann, names := (paramNames args).foldl (·.insert ·) {} }
  | .expr (.ListComp r _ gens) | .expr (.SetComp r _ gens) | .expr (.DictComp r _ _ gens)
  | .expr (.GeneratorExp r _ gens) =>
    let outside := match (gens.val[0]? : Option (StrataPython.comprehension SourceRange)) with
      | some (.mk_comprehension _ _ it _ _) => some it.ann
      | none => none
    some { range := r, outside, names := gens.val.foldl (fun s g => match g with
      | .mk_comprehension _ t _ _ _ => (walkExpr #[] t).foldl (fun s n => match n with
        | .expr (.Name _ x (.Store _)) => s.insert x.val
        | _ => s) s) {} }
  | _ => none

/-- `localScope? n`, with the names of a function's or class's body read from `t`, the
`scopeTable` of `n`'s module. -/
def localScopeIn (t : ScopeTable) (n : Node) : Option LocalScope :=
  match n with
  | .stmt (.FunctionDef _ _ args body ..) | .stmt (.AsyncFunctionDef _ _ args body ..) =>
    (blockRange? body.val).map fun range =>
      let s := t.names body.val
      { range, names := (s.bindings.map (·.name) ++ paramNames args).foldl
          (fun acc x => if s.outside.contains x then acc else acc.insert x) {} }
  | .stmt (.ClassDef _ _ _ _ body ..) =>
    (blockRange? body.val).map fun range =>
      { range, names := (t.names body.val).bindings.foldl (fun acc b => acc.insert b.name) {} }
  | n => localScope? n

/-- The names that the scopes enclosing a node bind, as a read at the node sees them
(`enclosingLocals`). Persistent hash sets, so that the set of a scope shares the set of the scopes
around it, and the scope adds only its own names. -/
structure Locals where
  /-- The names that a read at the node may get from an enclosing function's, `lambda`'s or
  comprehension's scope, or, for a node in a class's own body, from the class. -/
  names : Lean.PersistentHashSet String := {}
  /-- For a node in a class's own body, the names that the class binds. CPython 3.12 reads such a
  name in the class's namespace, then in the module's globals (`LOAD_NAME`), so a read before the
  class's own binding gets the module's. -/
  classNames : Lean.PersistentHashSet String := {}

/-- Whether an enclosing scope binds `x`, so that a read of it may get a binding other than the
module's. -/
def Locals.contains (l : Locals) (x : String) : Bool := l.names.contains x

/-- Whether no enclosing scope binds a name. -/
def Locals.isEmpty (l : Locals) : Bool := l.names.isEmpty

/-- Whether a read of `x` at the node may get the module's binding although an enclosing scope
binds `x`: the read is in a class's own body, and the class binds `x`. -/
def Locals.mayBeModule (l : Locals) (x : String) : Bool := l.classNames.contains x

/-- For each node, in order, the names that its enclosing function, class, `lambda` and
comprehension scopes bind (empty at module level), as CPython 3.12 resolves a read at the node
(`Locals`): a class's names only in the class's own body, where they are also its `classNames`,
not in the functions, `lambda`s and comprehensions nested in it. One pass with a stack of open
scopes. Each open scope keeps the names that a node that it encloses sees, and the names that the
scopes nested in it see from it: for a class, those around it. A node sees the set of the innermost
open scope that encloses it, shared: every scope below that one encloses the node exactly when it
encloses that scope's range, since a scope's range lies wholly inside or wholly outside another
scope's range and first iterable. A scope's set adds its own names to the set that its range sees,
so the pass takes time linear in the nodes and the names, times the persistent set's logarithm.
For a node that some open scopes don't enclose, e.g. a decorator or a comprehension's first
iterable, the pass also steps over those scopes, at most the nesting depth. Each body's names come
from `table`, the module's `scopeTable`. `AdmissionWalkTest` checks the result against the names
of the scopes that enclose each node, a class's only for its own body, on every AST of the
corpora. -/
def enclosingLocals (ns : Array Node) (table : ScopeTable := scopeTable ns) :
    Array Locals := Id.run do
  -- Each open scope, with the names that a node that it encloses sees, and those that a scope
  -- nested in it sees from it.
  let mut stack : Array (LocalScope × Locals × Lean.PersistentHashSet String) := #[]
  let mut out : Array Locals := #[]
  -- The innermost open scope that encloses `r`.
  let around (stack : Array (LocalScope × Locals × Lean.PersistentHashSet String))
      (r : SourceRange) := stack.findRev? (·.1.encloses r)
  for n in ns do
    let r := match n with
      | .stmt s => s.ann
      | .expr e => e.ann
    -- Close the scopes that ended before this node. Each pop removes one scope, so the loop
    -- runs at most once per scope, and once more per node.
    for _ in [0:stack.size] do
      if stack.back?.any fun (s, _) => s.range.stop.byteIdx ≤ r.start.byteIdx then
        stack := stack.pop
      else break
    out := out.push (((around stack r).map (·.2.1)).getD {})
    if let some s := localScopeIn table n then
      let outer := ((around stack s.range).map (·.2.2)).getD {}
      let all := s.names.fold (·.insert ·) outer
      match n with
      | .stmt (.ClassDef ..) =>
        stack := stack.push (s, { names := all, classNames := s.names.fold (·.insert ·) {} }, outer)
      | _ => stack := stack.push (s, { names := all }, all)
  return out

/-! ## Resolving bases -/

/-- The single binding of `name` in module `m`'s scope, if there is exactly one. -/
def ProgramInfo.onlyBinding? (p : ProgramInfo) (m name : String) : Option Binding :=
  match (p.modules.get? m).bind (·.scope.get? name) with
  | some #[b] => some b
  | _ => none

/-- The modules outside the program whose classes the rules know by name (`isCollectionRef`,
`isMetaclassRef`). A member of another module, e.g. one a spec declares, has bases the pass
doesn't know, so it doesn't resolve. -/
def knownBaseModules : List String :=
  ["typing", "dataclasses", "collections", "collections.abc", "abc", "enum"]

/-- A member of a module outside the program, if the rules know its module. -/
def outsideMember (module name : String) : BaseRef :=
  if knownBaseModules.contains module then .member module name else .unresolved

/-- The function that a decorator calls: `d` in `@d`, and `f` in `@f(…)`. -/
def decoratorCallee : expr SourceRange → expr SourceRange
  | .Call _ f _ _ => f
  | d => d

/-- Whether a decorator whose callee resolves to `r` returns the class that it decorates:
`dataclasses.dataclass`. Any other decorator may replace the class with any object. -/
def keepsClassRef : BaseRef → Bool
  | .member "dataclasses" "dataclass" => true
  | _ => false

mutual

/-- What `name`, read in module `m`'s scope, resolves to as a base. -/
def resolveName (p : ProgramInfo) (fuel : Nat) (m name : String) : BaseRef :=
  match fuel with
  | 0 => .unresolved
  | fuel + 1 =>
    match (p.modules.get? m).map (·.scope.getD name #[]) with
    | some #[] | none => if allBuiltinsSet.contains name then .builtin name else .unresolved
    | some #[b] => match b.source with
      | .cls =>
        if b.decorators.all (keepsClassRef <| resolveExpr p fuel m {} <| decoratorCallee ·) then
          .cls s!"{m}:{name}"
        else .unresolved
      | .importMember pm x =>
        -- `from pm import x` may bind the submodule `pm.x`, which is no class.
        if p.modules.contains s!"{pm}.{x}" then .unresolved
        else if p.modules.contains pm then resolveName p fuel pm x else outsideMember pm x
      | .assign v => resolveExpr p fuel m {} v
      | _ => .unresolved
    | some _ => .unresolved

/-- What an expression in module `m` resolves to as a base. `locals` are the names that its
enclosing function and class scopes bind; they resolve to nothing. -/
def resolveExpr (p : ProgramInfo) (fuel : Nat) (m : String) (locals : Locals)
    (e : expr SourceRange) : BaseRef :=
  match fuel with
  | 0 => .unresolved
  | fuel + 1 =>
    match e with
    | .Name _ n _ => if locals.contains n.val then .unresolved else resolveName p fuel m n.val
    | .Attribute _ (.Name _ v _) a _ =>
      if locals.contains v.val then .unresolved
      else match p.onlyBinding? m v.val with
        | some { source := .importModule path, .. } =>
          -- `path.a` may read the submodule `path.a`, which is no class.
          if p.modules.contains s!"{path}.{a.val}" then .unresolved
          else if p.modules.contains path then resolveName p fuel path a.val
          else outsideMember path a.val
        | _ => .unresolved
    | .Subscript _ v _ _ => resolveExpr p fuel m locals v
    | _ => .unresolved

end

/-- Whether decorator `d`, in module `m`, returns the class that it decorates (`keepsClassRef`).
`locals` are the names that the enclosing function and class scopes bind. -/
def keepsClass (p : ProgramInfo) (fuel : Nat) (m : String) (locals : Locals)
    (d : expr SourceRange) : Bool :=
  keepsClassRef (resolveExpr p fuel m locals (decoratorCallee d))

/-- The builtin collections, whose lookup PyHard models itself. -/
def builtinCollections : List String :=
  ["dict", "list", "set", "frozenset", "tuple", "str", "bytes", "bytearray"]

/-- The typing aliases of the builtin collections. -/
def typingCollections : List String :=
  ["Dict", "List", "Set", "FrozenSet", "Tuple", "DefaultDict", "OrderedDict", "Counter", "Deque",
   "Text"]

/-- The collections of the `collections` module. -/
def collectionsCollections : List String :=
  ["OrderedDict", "defaultdict", "Counter", "deque"]

/-- Whether a base that isn't a program class is a builtin collection. -/
def isCollectionRef : BaseRef → Bool
  | .builtin n => builtinCollections.contains n
  | .member "typing" n => typingCollections.contains n
  | .member "collections" n => collectionsCollections.contains n
  | _ => false

/-- Whether a base that isn't a program class is a metaclass. -/
def isMetaclassRef : BaseRef → Bool
  | .builtin "type" => true
  | .member "abc" "ABCMeta" | .member "enum" "EnumMeta" | .member "enum" "EnumType" => true
  | _ => false

/-- The program classes that the classes in `todo` derive from, themselves included, by a
depth-first search that spends one unit of fuel per class. `none` if the fuel runs out. -/
def ancestors (p : ProgramInfo) (fuel : Nat) (todo : List String) (seen : Std.HashSet String) :
    Option (Std.HashSet String) :=
  match todo with
  | [] => some seen
  | k :: rest =>
    if seen.contains k then ancestors p fuel rest seen
    else match fuel with
      | 0 => none
      | fuel + 1 =>
        let next := (((p.classes.get? k).map (·.bases.toList)).getD []).filterMap fun
          | .cls k' => some k'
          | _ => none
        ancestors p fuel (next ++ rest) (seen.insert k)
termination_by (fuel, todo.length)

/-- Whether class `key` derives from a base for which `pred` holds. `true` when the search's
fuel runs out, which rejects. -/
def derivesFrom (p : ProgramInfo) (pred : BaseRef → Bool) (key : String) : Bool :=
  match ancestors p (p.classes.size + 1) [key] {} with
  | none => true
  | some anc => anc.toList.any fun k => ((p.classes.get? k).map (·.bases.any pred)).getD false

/-! ## Attribute writes -/

/-- The attribute name that a call of `setattr`, `delattr`, `__setattr__` or `__delattr__`
writes: `some (some n)` for a literal name, `some none` for a computed one, and `none` if the
call is not one of these. The second component says whether the call deletes. -/
def attrWrite? : expr SourceRange → Option (Option String × Bool)
  | .Call _ f args kws =>
    let lit (i : Nat) : Option String :=
      if kws.val.isEmpty && args.val.all (fun | .Starred .. => false | _ => true) then
        (args.val[i]?).bind strLit?
      else none
    match f with
    | .Name _ n _ =>
      if n.val == "setattr" then some (lit 1, false)
      else if n.val == "delattr" then some (lit 1, true)
      else none
    | .Attribute _ _ a _ =>
      -- `C.__setattr__(o, "x", v)` or the bound `o.__setattr__("x", v)`.
      if a.val == "__setattr__" then some (lit (if args.val.size == 3 then 1 else 0), false)
      else if a.val == "__delattr__" then some (lit (if args.val.size == 2 then 1 else 0), true)
      else none
    | _ => none
  | _ => none

/-- What a receiver name denotes, for the first-write rule. -/
inductive Receiver where
  | cls (info : ClassInfo)
  | fn
  | other

/-- The receiver that a name in module `m` denotes: a program class or function if the name
isn't local and the module binds it once, by a `class` or `def` statement or by importing one
from a program module. A class statement with a decorator that may replace the class is another
receiver. -/
def receiverOf (p : ProgramInfo) (m : String) (locals : Locals) (name : String) :
    Receiver :=
  if locals.contains name then .other
  else
    let fuel := p.modules.fold (fun n _ mi => n + mi.nodes.size) 2
    let ofDef (mod x : String) : Option Receiver := match p.onlyBinding? mod x with
      | some b@{ source := .cls, .. } =>
        if b.decorators.all (keepsClass p fuel mod {}) then (p.classes.get? s!"{mod}:{x}").map .cls
        else some .other
      | some { source := .fn, .. } => some .fn
      | _ => none
    match p.onlyBinding? m name with
    | some { source := .importMember pm x, .. } => (ofDef pm x).getD .other
    | _ => (ofDef m name).getD .other

/-- The rejections of one attribute write: of attribute `name` on the receiver `base` (a name,
if it is one). `inLater` says whether the write sits in a function or a generator expression. -/
def checkAttrWrite (m : String) (p : ProgramInfo) (locals : Locals) (inLater : Bool)
    (base : Option String) (name : String) (isDel : Bool) (r : SourceRange) (text : String) :
    Array Rejection :=
  let rej rule message : Rejection := { rule, module := m, message, range := r }
  -- CPython calls an object's `keys` for `f(**o)`, `dict(o)` and `d.update(o)`, which the rules
  -- don't model, so no write may bind it. A write by a computed name is the analysis-based rule
  -- `computed-attribute-name`.
  (if name == "keys" && !isDel then
    #[rej .keysBinding s!"{text} written: CPython calls keys for f(**o), dict(o) and d.update(o)"]
  else #[]) ++
  if isDel then #[rej .rigidShapes s!"del {text}"]
  else if name == "__class__" || name == "__bases__" then
    if inLater then #[rej .frozenClassGraph s!"{text} written in a function"]
    else #[rej .unmodelledDunder s!"{text} written"]
  else match base.map (receiverOf p m locals) with
    | some (.cls c) =>
      if name == "mro" && derivesFrom p isMetaclassRef c.key then
        #[rej .metaclass s!"{text} written"]
      -- Outside the class body the name is not mangled: `C.__p` writes the key `__p`.
      else if c.ownNames.contains name then #[]
      else #[rej .rigidShapes s!"{text} written outside the class statement"]
    | some .fn => #[rej .rigidShapes s!"{text} written after the def"]
    | _ => #[]

/-- The range of code that runs later than the statement around it: a function's body, a
`lambda`'s body, or a generator expression. -/
def laterRange? : Node → Option SourceRange
  | .stmt (.FunctionDef _ _ _ body ..) | .stmt (.AsyncFunctionDef _ _ _ body ..) =>
    match body.val[0]?, body.val.back? with
    | some first, some last => some ⟨first.ann.start, last.ann.stop⟩
    | _, _ => none
  | .expr (.Lambda _ _ e) => some e.ann
  | .expr (.GeneratorExp r ..) => some r
  | _ => none

/-- The rejections for object shapes and the class graph, over one module's nodes. A write
through a receiver that the syntax doesn't decide, e.g. `self.x` or `cls.x`, is left to the
analysis-based rule `firstWriteAfterInit`. -/
def checkShapes (p : ProgramInfo) (mi : ModuleInfo) : Array Rejection := Id.run do
  let m := mi.name
  let ns := mi.nodes
  let locals := enclosingLocals ns mi.scopes
  let later := outermost (ns.filterMap laterRange?)
  let fuel := p.modules.fold (fun n _ mi => n + mi.nodes.size) 2
  let rej rule r message : Rejection := { rule, module := m, message, range := r }
  -- The exact range of every callee, to tell `setattr(…)` from `setattr` used as a value.
  let callees : Std.HashSet (Nat × Nat) := ns.foldl (fun s n => match n with
    | .expr (.Call _ f _ _) => s.insert (f.ann.start.byteIdx, f.ann.stop.byteIdx)
    | _ => s) {}
  let isCallee (r : SourceRange) := callees.contains (r.start.byteIdx, r.stop.byteIdx)
  -- The scopes in which a write's receiver `e` may resolve: `loc`, and the module's too when `e`'s
  -- name is one that a read in a class's own body may get from the module
  -- (`Locals.mayBeModule`), e.g. `K` in a method's default `d=setattr(K, "x", 1)` before the
  -- class's `def K`. The write rules check the receiver in each of them.
  let views (loc : Locals) (e : expr SourceRange) : Array Locals :=
    let root := match e with
      | .Name _ x _ | .Attribute _ (.Name _ x _) _ _ => some x.val
      | _ => none
    if root.any loc.mayBeModule then #[loc, {}] else #[loc]
  -- The rejections of `rs`, each once.
  let once (rs : Array Rejection) : Array Rejection := rs.foldl (fun acc x =>
    if acc.any fun y => y.rule == x.rule && y.message == x.message then acc else acc.push x) #[]
  let mut out : Array Rejection := #[]
  for (n, loc) in ns.zip locals do
    match n with
    | .expr (.Attribute r v a ctx) =>
      let base := match v with
        | .Name _ x _ => some x.val
        | _ => none
      let text := s!"{base.getD "…"}.{a.val}"
      if isWrite ctx then
        let isDel := match ctx with | .Del _ => true | _ => false
        out := out ++ once ((views loc v).flatMap fun l =>
          checkAttrWrite m p l (withinAny later r) base a.val isDel r text)
      else if (a.val == "__setattr__" || a.val == "__delattr__") && !isCallee r then
        out := out.push (rej .rigidShapes r s!"{text} used as a value")
      else if a.val == "__mro__" then
        -- The rules model `__mro__` only on a program class.
        match resolveExpr p fuel m loc v with
        | .cls _ => pure ()
        | _ => out := out.push (rej .unmodelledDunder r s!"{text} on a receiver that isn't a program class")
    | .expr (.Name r x ctx) =>
      if !isWrite ctx && (x.val == "setattr" || x.val == "delattr") && !isCallee r then
        out := out.push (rej .rigidShapes r s!"{x.val} used as a value")
    | .expr call@(.Call r _ args _) =>
      -- The name rules check `setattr(…)` and `delattr(…)`; these rules add the `__setattr__`
      -- and `__delattr__` forms, and the first writes of both.
      let viaDunder := match call with
        | .Call _ (.Attribute ..) _ _ => true
        | _ => false
      match attrWrite? call with
      | some (none, _) =>
        if viaDunder then
          out := out.push (rej .rigidShapes r "an attribute written by a computed name")
      | some (some a, isDel) =>
        let recv := (args.val[0]? : Option (expr SourceRange))
        let base := match recv with
          | some (.Name _ x _) => some x.val
          | _ => none
        let text := s!"{base.getD "…"}.{a}"
        let ls := match recv with
          | some e => views loc e
          | none => #[loc]
        out := out ++ once (ls.flatMap fun l => checkAttrWrite m p l (withinAny later r) base a isDel r text)
        -- A literal dunder name is a write of that dunder.
        if viaDunder && isDunder a && a != "__class__" && a != "__bases__" then
          out := out.push (match dunderAttrDenied a with
            | some rule => rej rule r s!"{text} written"
            | none => match a with
              | "__del__" => rej .finalization r s!"{text} written"
              | "__instancecheck__" | "__subclasscheck__" => rej .mroBypass r s!"{text} written"
              | _ => rej .unmodelledDunder r s!"{text} written")
      | none => pure ()
    | _ => pure ()
  return out

/-! ## Class bodies -/

/-- The name a decorator applies to a property chain (`@size.setter`), if it is one. -/
def propertyChainOf? : expr SourceRange → Option String
  | .Attribute _ (.Name _ n _) a _ =>
    if a.val == "setter" || a.val == "getter" || a.val == "deleter" then some n.val else none
  | _ => none

/-- Whether a decorator is the builtin `property`: the name, unbound in the module. -/
def isProperty (p : ProgramInfo) (m : String) : expr SourceRange → Bool
  | .Name _ n _ => n.val == "property" && (p.modules.get? m).all (!·.scope.contains "property")
  | _ => false

/-- Whether a decorator is `typing.overload`, through the module's imports. -/
def isOverload (p : ProgramInfo) (m : String) : expr SourceRange → Bool
  | .Name _ n _ => match p.onlyBinding? m n.val with
    | some { source := .importMember "typing" "overload", .. } => true
    | _ => false
  | .Attribute _ (.Name _ t _) n _ => n.val == "overload" && match p.onlyBinding? m t.val with
    | some { source := .importModule "typing", .. } => true
    | _ => false
  | _ => false

/-- Whether binding `b` again after the earlier bindings `prev` of its name is allowed: a
property's setter, getter or deleter after the `@property` def, or a `def` after
`typing.overload` stubs. -/
def rebindingAllowed (p : ProgramInfo) (m : String) (prev : Array Binding) (b : Binding) : Bool :=
  b.isDef && (
    (prev[0]?.any fun x => x.isDef && x.decorators.any (isProperty p m)) &&
      b.decorators.any (propertyChainOf? · == some b.name) ||
    prev.all fun x => x.isDef && x.decorators.any (isOverload p m))

/-- The kind of a statement that branches or loops, as the message names it. -/
def compoundKind? : stmt SourceRange → Option String
  | .If .. => some "an if statement"
  | .For .. | .AsyncFor .. => some "a for statement"
  | .While .. => some "a while statement"
  | .With .. | .AsyncWith .. => some "a with statement"
  | .Try .. | .TryStar .. => some "a try statement"
  | .Match .. => some "a match statement"
  | _ => none

/-- The walruses of a statement that sit under a condition (`a if c else b`, `and`, `or`),
outside `lambda`s and comprehensions: they bind only on some runs. -/
def conditionalWalrus (s : stmt SourceRange) : Array SourceRange :=
  let ns := walkStmt #[] s
  let conds := ns.filterMap fun
    | .expr (.IfExp r ..) | .expr (.BoolOp r ..) => some r
    | _ => none
  let hidden := outermost <| ns.filterMap fun
    | .expr (.Lambda _ _ body) => some body.ann
    | .expr (.ListComp r ..) | .expr (.SetComp r ..) | .expr (.DictComp r ..)
    | .expr (.GeneratorExp r ..) => some r
    | _ => none
  ns.filterMap fun
    | .expr (.NamedExpr r _ _) =>
      if !withinAny hidden r && conds.any (within r ·) then some r else none
    | _ => none

/-- The rejections for one class body. -/
def checkClassBody (p : ProgramInfo) (m cls : String) (body : Array (stmt SourceRange)) :
    Array Rejection := Id.run do
  let rej rule r message : Rejection := { rule, module := m, message, range := r }
  let outside := declaredOutside body
  let mut out : Array Rejection := #[]
  let mut seen : Std.HashMap String (Array Binding) := {}
  for s in body do
    match compoundKind? s with
    | some kind => out := out.push (rej .classNamespace s.ann s!"{kind} in class {cls}")
    | none =>
      for r in conditionalWalrus s do
        out := out.push (rej .classNamespace r s!"a walrus under a condition in class {cls}")
      for b in bindings s do
        if outside.contains b.name then continue
        let name := mangle cls b.name
        let prev := seen.getD name #[]
        if !prev.isEmpty && !rebindingAllowed p m prev b then
          out := out.push (rej .classNamespace b.range s!"{b.name} bound twice in class {cls}")
        seen := seen.insert name (prev.push b)
  return out

/-- The builtin collections of `collectionOwnAttrs` that the base `b` stands for: a typing alias
stands for its origin. -/
def collectionOrigins : BaseRef → List String
  | .builtin n => if builtinCollections.contains n then [n] else []
  | .member "typing" n => match n with
    | "Dict" => ["dict"] | "List" => ["list"] | "Set" => ["set"] | "FrozenSet" => ["frozenset"]
    | "Tuple" => ["tuple"] | "Text" => ["str"] | "DefaultDict" => ["collections.defaultdict"]
    | "OrderedDict" => ["collections.OrderedDict"] | "Counter" => ["collections.Counter"]
    | "Deque" => ["collections.deque"]
    | _ => []
  | .member "collections" n => if collectionsCollections.contains n then [s!"collections.{n}"] else []
  | _ => []

/-- Whether a class statement passes `metaclass=` or `**` arguments. -/
def hasMetaclassKeyword (kws : Ann (Array (keyword SourceRange)) SourceRange) : Bool :=
  kws.val.any fun kw => match kw with
    | .mk_keyword _ k _ => match k.val with
      | none => true
      | some k => k.val == "metaclass"

/-- The rejections for one module's class statements. -/
def checkClasses (p : ProgramInfo) (mi : ModuleInfo) : Array Rejection := Id.run do
  let m := mi.name
  let rej rule r message : Rejection := { rule, module := m, message, range := r }
  let mut out : Array Rejection := #[]
  for n in mi.nodes do
    if let .stmt (.ClassDef r name bases kws body ..) := n then
      out := out ++ checkClassBody p m name.val body.val
      if hasMetaclassKeyword kws then
        out := out.push (rej .metaclass r s!"metaclass= or ** on class {name.val}")
      if let some c := p.classes.get? s!"{m}:{r.start.byteIdx}" then
        -- CPython calls an object's `keys` for `f(**o)`, `dict(o)` and `d.update(o)`, which the
        -- rules don't model, so a class statement may bind it in no way (`classNames`).
        for (b, br) in c.bindings do
          if b == "keys" then
            out := out.push (rej .keysBinding br s!"keys bound in class {name.val}, which CPython calls for f(**o), dict(o) and d.update(o)")
        for (b, ref) in bases.val.zip c.bases do
          if let .unresolved := ref then
            out := out.push
              (rej .computedBase b.ann s!"a base of class {name.val} that the pass can't resolve")
        if derivesFrom p isMetaclassRef c.key then
          out := out.push (rej .metaclass r s!"class {name.val} derives from type")
        if derivesFrom p isCollectionRef c.key then
          -- The class and the program classes it inherits from may define no name that a builtin
          -- collection of its hierarchy has, nor a hook that its C code calls (`collectionHooks`):
          -- CPython's C code calls some such overrides and skips others.
          match ancestors p (p.classes.size + 1) [c.key] {} with
          | none =>
            out := out.push
              (rej .mroBypass r s!"class {name.val}, whose hierarchy the pass can't follow")
          | some anc =>
            let has : Std.HashSet String := anc.fold (fun s k => match p.classes.get? k with
              | some a => a.bases.foldl (fun s b => (collectionOrigins b).foldl
                  (fun s o => (collectionAttrs o).foldl (·.insert ·) s) s) s
              | none => s) (collectionHooks.foldl (·.insert ·) {})
            for k in anc.toList do
              if let some a := p.classes.get? k then
                for (meth, mr) in a.bindings do
                  if has.contains meth then
                    let message :=
                      s!"{meth} in class {a.name}, which {name.val} inherits from a builtin collection"
                    out := out.push { rule := .mroBypass, module := a.module, range := mr, message }
  return out

/-! ## The program -/

/-- The strings of a literal value of `__slots__`, each with its range: a string is one entry, and
a tuple or list gives its strings. -/
def slotStrings : expr SourceRange → Array (String × SourceRange)
  | .Tuple _ es _ | .List _ es _ => es.val.filterMap fun e => (strLit? e).map (·, e.ann)
  | e => ((strLit? e).map (·, e.ann)).toArray

/-- The entries of the `__slots__` that statement `s` of a class body assigns (`slotStrings`), or
`none` when `s` assigns no `__slots__`: `__slots__ = v` and `__slots__: T = v` both assign it. -/
def slotEntries? : stmt SourceRange → Option (Array (String × SourceRange))
  | .Assign _ ts v _ =>
    if ts.val.any (fun | .Name _ x _ => x.val == "__slots__" | _ => false) then some (slotStrings v)
    else none
  | .AnnAssign _ (.Name _ x _) _ v _ => if x.val == "__slots__" then v.val.map slotStrings else none
  | _ => none

/-- The names that `@dataclass` may add to a class's namespace, with any of its options. -/
def dataclassGeneratedNames : List String :=
  ["__init__", "__repr__", "__eq__", "__hash__", "__setattr__", "__delattr__", "__lt__", "__le__",
   "__gt__", "__ge__", "__match_args__", "__dataclass_fields__", "__dataclass_params__",
   "__getstate__", "__setstate__", "__slots__", "__weakref__"]

/-- The names that a class statement binds as its class's attributes or its instances' attributes,
not mangled, each with its range: those that its body binds, the entries of a literal `__slots__`,
and, for a class that a decorator of `decos` makes a dataclass, its annotated fields, which the
generated `__init__` writes, and the names that `@dataclass` generates (at the decorator). A rule
that a name must not be bound (`keys`, a builtin collection's names) checks them all. -/
def classNames (p : ProgramInfo) (fuel : Nat) (m : String) (locals : Locals)
    (decos : Array (expr SourceRange)) (body : Array (stmt SourceRange)) :
    Array (String × SourceRange) :=
  let bound := (scopeBindings body).map fun b => (b.name, b.range)
  let slots := body.flatMap fun s => (slotEntries? s).getD #[]
  let dataclass := decos.find? fun d =>
    resolveExpr p fuel m locals (decoratorCallee d) matches .member "dataclasses" "dataclass"
  let generated := match dataclass with
    | some d =>
      (body.filterMap fun
        | .AnnAssign r (.Name _ x _) _ _ _ => some (x.val, r)
        | _ => none) ++ (dataclassGeneratedNames.map (·, d.ann)).toArray
    | none => #[]
  bound ++ slots ++ generated

/-- The class statements of a module, with their bases resolved. Every class is keyed by
`module:start`; one at module level also by `module:name`, the key that names resolve to. -/
def moduleClasses (p : ProgramInfo) (mi : ModuleInfo) : Array ClassInfo := Id.run do
  let locals := enclosingLocals mi.nodes mi.scopes
  let mut out := #[]
  for (n, loc) in mi.nodes.zip locals do
    if let .stmt (.ClassDef r name bases _ body decos _) := n then
      let fuel := mi.nodes.size + 1
      let refs := bases.val.map fun b => match b with
        | .Starred .. => .unresolved
        | b => resolveExpr p fuel mi.name loc b
      let bs := scopeBindings body.val
      let own := bs.foldl (fun s b => s.insert (mangle name.val b.name)) {}
      let bindings := classNames p fuel mi.name loc decos.val body.val
      let key := s!"{mi.name}:{r.start.byteIdx}"
      let info : ClassInfo :=
        { key, module := mi.name, name := name.val, range := r, bases := refs, ownNames := own,
          bindings }
      out := out.push info
      if loc.isEmpty then out := out.push { info with key := s!"{mi.name}:{name.val}" }
  return out

/-- The class rules' view of a program. Bases resolve without the class table, which
resolution doesn't need. -/
def programInfo (modules : Array ModuleInfo) (specs : List (String × List String) := []) :
    ProgramInfo :=
  let p0 : ProgramInfo := { modules := modules.foldl (fun m mi => m.insert mi.name mi) {},
                            classes := {}
                            imports := .ofModules (modules.map fun mi => (mi.name, mi.stmts)) specs }
  let classes := modules.foldl (fun m mi => (moduleClasses p0 mi).foldl
    (fun m c => m.insert c.key c) m) {}
  { p0 with classes }

/-! ## Rebinding -/

/-- The names a class statement relies on: those that its bases, decorators and field
annotations use (the first name of an attribute chain). -/
def classDependencies (bases decos : Array (expr SourceRange))
    (body : Array (stmt SourceRange)) : List String :=
  let anns := body.filterMap fun
    | .AnnAssign _ _ a _ _ => some a
    | _ => none
  let ns := (bases ++ decos ++ anns).foldl walkExpr #[]
  ns.toList.filterMap fun
    | .expr (.Name _ n ctx) => if isWrite ctx then none else some n.val
    | _ => none

/-- The class statements of a scope's body, outside its nested scopes. -/
def scopeClasses (body : Array (stmt SourceRange)) : Array (stmt SourceRange) :=
  let ns := nodes body
  let inner := outermost (ns.filterMap innerScope?)
  ns.filterMap fun
    | .stmt s@(.ClassDef r ..) => if withinAny inner r then none else some s
    | _ => none

/-- The names that the class statements `classes` rely on. -/
def classesDependencies (classes : Array (stmt SourceRange)) : Std.HashSet String :=
  classes.foldl (fun s c => match c with
    | .ClassDef _ _ bases _ cbody decos _ =>
      (classDependencies bases.val decos.val cbody.val).foldl (·.insert ·) s
    | _ => s) {}

/-- The names that the class statements in a scope's body rely on. -/
def scopeDependencies (body : Array (stmt SourceRange)) : Std.HashSet String :=
  classesDependencies (scopeClasses body)

/-- The rejections of the rebinding rule in one scope, whose bindings are `bs`.
`scopeSeesClass n` says whether a class statement can see the scope's binding of `n`, and
`dependencies` are the names that the class statements in this scope rely on. -/
def checkRebindingIn (m : String) (bs : Array Binding) (scopeSeesClass : String → Bool)
    (dependencies : Std.HashSet String) : Array Rejection := Id.run do
  let rej r message : Rejection := { rule := .rebinding, module := m, message, range := r }
  -- Names imported from typing or dataclasses, and class names, are bound once.
  let fixed : Std.HashSet String := bs.foldl (fun s b => match b.source with
    | .cls | .importMember "typing" _ | .importMember "dataclasses" _ => s.insert b.name
    | _ => s) {}
  let mut out : Array Rejection := #[]
  let mut count : Std.HashMap String Nat := {}
  for b in bs do
    let k := count.getD b.name 0
    count := count.insert b.name (k + 1)
    if k ≥ 1 && (fixed.contains b.name || dependencies.contains b.name) then
      out := out.push (rej b.range s!"{b.name} bound again")
    else if !isDunder b.name && allBuiltinsSet.contains b.name && scopeSeesClass b.name then
      out := out.push
        (rej b.range s!"the builtin {b.name} bound where a class statement can see it")
  return out

/-- The rejections of the rebinding rule over a module: its own scope, with the stores that
functions declare `global`, and every function and class body in it. -/
def checkRebinding (mi : ModuleInfo) : Array Rejection :=
  let m := mi.name
  let ns := mi.nodes
  let table := mi.scopes
  let moduleHasClass := ns.any fun | .stmt (.ClassDef ..) => true | _ => false
  -- Stores in a function or class body of names it declares `global` bind in the module.
  let globalStores := ns.flatMap fun
    | .stmt (.FunctionDef _ _ _ body ..) | .stmt (.AsyncFunctionDef _ _ _ body ..)
    | .stmt (.ClassDef _ _ _ _ body ..) =>
      let s := table.names body.val
      if s.globals.isEmpty then #[] else s.bindings.filter (s.globals.contains ·.name)
    | _ => #[]
  let moduleScope := checkRebindingIn m (scopeBindings mi.stmts ++ globalStores)
    (fun _ => moduleHasClass) (scopeDependencies mi.stmts)
  let inner := ns.flatMap fun
    | .stmt (.FunctionDef _ _ args body ..) | .stmt (.AsyncFunctionDef _ _ args body ..) =>
      let s := table.names body.val
      let bs := (paramBindings args ++ s.bindings).filter (!s.outside.contains ·.name)
      checkRebindingIn m bs (fun _ => s.hasClass) (classesDependencies s.classes)
    | .stmt (.ClassDef _ _ _ _ body ..) =>
      let s := table.names body.val
      let bs := s.bindings.filter (!s.outside.contains ·.name)
      -- A class body's own field annotations see its names, and so do nested classes.
      let ownAnns : Std.HashSet String := body.val.foldl (fun s st => match st with
        | .AnnAssign _ _ a _ _ => (walkExpr #[] a).foldl (fun s n => match n with
          | .expr (.Name _ x _) => s.insert x.val
          | _ => s) s
        | _ => s) {}
      checkRebindingIn m bs (fun n => s.hasClass || ownAnns.contains n)
        (classesDependencies s.classes)
    | _ => #[]
  moduleScope ++ inner

end

end StrataPython.Admission
