/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Builtins
public import StrataPython.Dyn.Sem.Mro
public import Std.Data.HashMap
public import Std.Data.HashSet
public import Lean.Data.PersistentHashSet

/-! # The admission pass's rules for objects, classes and bindings

PyHard gives each object a fixed set of attributes, each class a fixed place in the class graph,
and each class body a fixed set of names. These rules reject what breaks that, from the syntax.
Class bases resolve by default to nothing: a base is resolved only to a class statement of the
program, a builtin, or a member of a module that isn't the program's, through imports and
aliases bound once, or to several of them that it may stand for (SHAPE-7): a base `X if c else Y`,
or a name that each branch of one `if` statement at the module's top level binds.

The searches over the class graph run with fuel. When the fuel runs out, the answer is the one
that rejects (the class may derive from `dict`), so a fuel that is too small only rejects more.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange Ann)
open StrataPython (stmt expr arguments arg alias keyword excepthandler)

public section

/-- The class statements of the module body `stmts`, by name: the first one for a name that two
of them bind. -/
def topClasses (stmts : Array (stmt SourceRange)) : Std.HashMap String (stmt SourceRange) :=
  stmts.foldl (fun mp s => match s with
    | .ClassDef _ n .. => if mp.contains n.val then mp else mp.insert n.val s
    | _ => mp) {}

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
  /-- The names that a function or class body of the module stores through `global`. -/
  globalStores : Std.HashSet String := {}
  /-- The assignments in the branches of its top-level `if` statements (`ifBranchAssignments`). -/
  ifBranches : Std.HashMap Nat (Nat × Bool)
  /-- The class statements of the module body, by name (`topClasses`). -/
  classStmts : Std.HashMap String (stmt SourceRange) := topClasses stmts

/-- What a class base resolves to. -/
inductive BaseRef where
  /-- A class statement of the program, by its key `module:name` (`module:start` if nested). -/
  | cls (key : String)
  /-- A builtin, by name. -/
  | builtin (name : String)
  /-- A member of a module that isn't the program's and whose classes the rules know, e.g.
  `typing.Dict` (`knownBaseModules`). -/
  | member (module name : String)
  /-- A member of another module that isn't the program's, e.g. one that a spec declares. -/
  | outside (module name : String)
  /-- One of the candidates, depending on a run-time value (SHAPE-7). Each rule quantifies over
  them: it rejects if a candidate breaks it. -/
  | oneOf (cands : List BaseRef)
  /-- Anything else. -/
  | unresolved
  deriving Inhabited, BEq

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
  /-- The entries of its `__slots__`, each with its range, if its body assigns `__slots__`
  (`slotEntries?`). -/
  slots : Option (Array (String × SourceRange)) := none

/-- A class in one world of the class graph (SHAPE-7): its MRO, by the names of its classes (`m:C`
for a program class, e.g. `builtins.KeyError` for another one), and the MRO of its solid base,
the class whose instance layout its own is (CPython's `solid_base`). A class whose bases the rules
don't know, e.g. `int`, stands in an MRO for itself followed by `object`. The solid base is `none`
when a class of the world has a layout that the rules don't model, e.g. `int`. A
TypedDict class's MRO is CPython's: its own name, then `Generic` if it is a base, then `dict`'s. -/
structure ClassWorld where
  mro : List String
  solidMro : Option (List String)
  typedDict : Bool := false
  deriving BEq, Inhabited

/-- The worlds of a program class. -/
inductive ClassWorlds where
  /-- Its possible MROs, at most 4. -/
  | worlds (ws : List ClassWorld)
  /-- Its bases have more than 4 possible MROs. -/
  | tooMany
  /-- CPython 3.12 fails to create the class in some world, and why. -/
  | fails (why : String)
  /-- The rules can't follow its hierarchy, e.g. on a cycle. -/
  | unknown
  deriving Inhabited

/-- What the class rules know about the whole program. -/
structure ProgramInfo where
  modules : Std.HashMap String ModuleInfo
  classes : Std.HashMap String ClassInfo
  /-- The members that specs declare, as `(module, name)`. -/
  specMembers : Std.HashSet (String × String) := {}
  /-- The classes that specs declare with an exception class among their bases, as
  `(module, name)`. -/
  specExceptions : Std.HashSet (String × String) := {}
  /-- The program classes at a module's top level that name a class among their bases, by the
  base's key, as `(module, name)`. A class whose base may be one of several classes is under each
  of them. -/
  subclasses : Std.HashMap String (Array (String × String)) := {}
  /-- The worlds of each class, by its key (`classWorldsOf`). -/
  worlds : Std.HashMap String ClassWorlds := {}
  /-- Whether each class is an exception class in every world, by its key
  (`surelyExceptionOf`). -/
  exceptionClasses : Std.HashMap String Bool := {}
  /-- The names that PySpec model modules bind to a model class, as `(module, name)`, each with
  why an instance of the class may hold a value of a type that the pass doesn't follow, or
  `none` when it can't (`modelOpenness`). -/
  modelClasses : Std.HashMap (String × String) (Option String) := {}
  /-- The PySpec model modules, by their dotted names. -/
  modelModules : Std.HashSet String := {}
  /-- The names that PySpec model modules bind to a type alias, as `(module, name)`. -/
  modelAliases : Std.HashSet (String × String) := {}
  /-- The names that PySpec model modules bind to a function or a ghost, as `(module, name)`. -/
  modelValues : Std.HashSet (String × String) := {}
  /-- What the program's imports load, to tell a submodule `p.q` from `p`'s attribute. -/
  imports : ImportFacts := {}
  /-- The names that each program module deletes, or declares `global`, anywhere
  (`unstableNames`). A module without an entry is scanned where needed. -/
  unstable : Std.HashMap String (Std.HashSet String) := {}

/-! ## Names -/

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

/-- The bindings that the function and class bodies among `ns` make in the module through
`global`, with each body's names read from `table`, the module's `scopeTable`. -/
def globalStoreBindings (ns : Array Node) (table : ScopeTable := scopeTable ns) : Array Binding :=
  ns.flatMap fun
    | .stmt (.FunctionDef _ _ _ body ..) | .stmt (.AsyncFunctionDef _ _ _ body ..)
    | .stmt (.ClassDef _ _ _ _ body ..) =>
      let s := table.names body.val
      if s.globals.isEmpty then #[] else s.bindings.filter (s.globals.contains ·.name)
    | _ => #[]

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
    (blockRange? body.val).map fun range =>
      let out := declaredOutside body.val
      let names := ((scopeBindings body.val (declaredLocal := true)).map (·.name) ++
        paramNames args).foldl
        (fun s n => if out.contains n then s else s.insert n) {}
      { range, names }
  | .stmt (.ClassDef _ _ _ _ body ..) =>
    (blockRange? body.val).map fun range =>
      { range, names := (scopeBindings body.val).foldl (fun s b => s.insert b.name) {} }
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
doesn't know, so it isn't resolved as a class base. -/
def knownBaseModules : List String :=
  ["typing", "dataclasses", "collections", "collections.abc", "abc", "enum"]

/-- A member of a module outside the program. -/
def outsideMember (module name : String) : BaseRef :=
  if knownBaseModules.contains module then .member module name else .outside module name

/-- The function that a decorator calls: `d` in `@d`, and `f` in `@f(…)`. -/
def decoratorCallee : expr SourceRange → expr SourceRange
  | .Call _ f _ _ => f
  | d => d

/-- Whether a decorator whose callee resolves to `r` returns the class that it decorates:
`dataclasses.dataclass`. Any other decorator may replace the class with any object. -/
def keepsClassRef : BaseRef → Bool
  | .member m n => m == "dataclasses" && n == "dataclass"
  | .cls _ | .builtin _ | .outside .. | .unresolved => false
  | .oneOf cs => !cs.isEmpty && cs.attach.all fun ⟨c, _⟩ => keepsClassRef c

/-- The assignments to a name alone (`singleAssignment?`) that are statements of a branch of an
`if` statement of `stmts`, a module's top level: for each, by the name's start, the index of the
`if` statement in `stmts`, and whether the branch is its body (`true`) or its `else` part. -/
def ifBranchAssignments (stmts : Array (stmt SourceRange)) : Std.HashMap Nat (Nat × Bool) :=
  stmts.zipIdx.foldl (fun m (st, i) => match st with
    | .If _ _ body orelse =>
      let add (m : Std.HashMap Nat (Nat × Bool)) (branch : Array (stmt SourceRange)) (isBody : Bool) :=
        branch.foldl (fun m s => match singleAssignment? s with
          | some (r, _) => m.insert r.start.byteIdx (i, isBody)
          | none => m) m
      add (add m body.val true) orelse.val false
    | _ => m) {}

/-- The values of the two bindings `b₁` and `b₂` of a name when they are its two assignments in the
two branches of one `if` statement at a module's top level, `if c: B = X` and `else: B = Y`, each
a statement of its branch itself. `branches` are the module's assignments in such branches
(`ifBranchAssignments`). Then the name stands for one of the two values (SHAPE-7). -/
def ifElseValues? (branches : Std.HashMap Nat (Nat × Bool)) (b₁ b₂ : Binding) :
    Option (expr SourceRange × expr SourceRange) :=
  match b₁.source, b₂.source with
  | .assign v₁, .assign v₂ =>
    match branches[b₁.range.start.byteIdx]?, branches[b₂.range.start.byteIdx]? with
    | some (i, true), some (j, false) => if i == j then some (v₁, v₂) else none
    | _, _ => none
  | _, _ => none

/-- One of the candidates `cs`, as `BaseRef.oneOf`, with the candidates of a candidate that is itself
`oneOf` in its place and each candidate once: a chain of conditional aliases, e.g. `A1 = A0 if c
else A0`, `A2 = A1 if c else A1`, gives as few candidates as it has classes. -/
def BaseRef.anyOf (cs : List BaseRef) : BaseRef :=
  match (cs.flatMap fun | .oneOf ds => ds | c => [c]).eraseDups with
  | [c] => c
  | ds => .oneOf ds

/-- What a call of `resolveNameM` or `bareNameM` has computed, by module and name: the base that
the name resolves to (`refs`), and whether it surely stands for a value that isn't subscripted
(`bare`). Each name is computed once per memo. -/
structure ResolveMemo where
  refs : Std.HashMap (String × String) BaseRef := {}
  bare : Std.HashMap (String × String) Bool := {}

mutual

/-- Whether `name`, read in module `m`'s scope, surely stands for a value that isn't subscripted
(`bareValueM`): a builtin that nothing binds, or a name bound once by a `class` statement, by an
import from a module outside the program, or by an assignment of such a value, also through the
two branches of one `if` statement, as `resolveNameM` follows it. Each name is computed once per
memo, so that a chain of names bound in both branches of an `if` statement costs its length, not
two to the power of it; a name that its own value reads, through a cycle of aliases, isn't surely
bare. `fuel` bounds the steps; running out gives `false`. -/
def bareNameM (p : ProgramInfo) : Nat → String → String → StateM ResolveMemo Bool
  | 0, _, _ => pure false
  | fuel + 1, m, name => do
    if let some b := (← get).bare[(m, name)]? then return b
    modify fun s => { s with bare := s.bare.insert (m, name) false }
    let r ← (if (p.modules.get? m).any (·.globalStores.contains name) then pure false else
      match (p.modules.get? m).map (·.scope.getD name #[]) with
      | some #[] | none => pure (allBuiltinsSet.contains name)
      | some #[b] => match b.source with
        | .cls => pure true
        | .importMember pm x =>
          if p.modules.contains s!"{pm}.{x}" then pure false
          else if p.modules.contains pm then bareNameM p fuel pm x else pure true
        | .assign v => bareValueM p fuel m {} v
        | _ => pure false
      | some #[b₁, b₂] =>
        match (p.modules.get? m).bind (ifElseValues? ·.ifBranches b₁ b₂) with
        | some (v₁, v₂) => do
          let r₁ ← bareValueM p fuel m {} v₁
          let r₂ ← bareValueM p fuel m {} v₂
          pure (r₁ && r₂)
        | none => pure false
      | some _ => pure false : StateM ResolveMemo Bool)
    modify fun s => { s with bare := s.bare.insert (m, name) r }
    pure r

/-- Whether `e`, read in module `m` where the enclosing scopes bind `locals`, surely stands for a
value that isn't subscripted: a name (`bareNameM`), or an attribute of an imported module. A
subscript of a value that may be subscripted already, e.g. `B[str]` after `B = List[int]`, is no
base that CPython 3.12 creates (`List[int]` "is not a generic class"), so `resolveExprM` resolves
it to nothing, rather than to the head `List`. -/
def bareValueM (p : ProgramInfo) : Nat → String → Locals → expr SourceRange →
    StateM ResolveMemo Bool
  | 0, _, _, _ => pure false
  | fuel + 1, m, locals, e => match e with
    | .Name _ n _ => if locals.contains n.val then pure false else bareNameM p fuel m n.val
    | .Attribute _ (.Name _ v _) a _ =>
      if locals.contains v.val then pure false
      else match p.onlyBinding? m v.val with
        | some { source := .importModule path, .. } =>
          if p.modules.contains s!"{path}.{a.val}" then pure false
          else if p.modules.contains path then bareNameM p fuel path a.val else pure true
        | _ => pure false
    | _ => pure false

end

mutual

/-- What `name`, read in module `m`'s scope, resolves to as a base. A name that a function or
class body stores through `global` resolves to nothing, and a name bound twice only by the two
branches of one `if` statement to one of its two values (`ifElseValues?`). Each name resolves
once per memo, so that a chain of conditional aliases costs its length, not two to the power of
it; a name that its own resolution reads, through a cycle of aliases, resolves to nothing. -/
def resolveNameM (p : ProgramInfo) : Nat → String → String → StateM ResolveMemo BaseRef
  | 0, _, _ => pure .unresolved
  | fuel + 1, m, name => do
    if let some r := (← get).refs[(m, name)]? then return r
    modify fun s => { s with refs := s.refs.insert (m, name) .unresolved }
    let r ← (if (p.modules.get? m).any (·.globalStores.contains name) then pure .unresolved else
      match (p.modules.get? m).map (·.scope.getD name #[]) with
      | some #[] | none => pure (if allBuiltinsSet.contains name then .builtin name else .unresolved)
      | some #[b] => match b.source with
        | .cls =>
          pure (if b.decorators.all fun d =>
              keepsClassRef ((resolveExprM p fuel m {} (decoratorCallee d)).run' {})
            then .cls s!"{m}:{name}" else .unresolved)
        | .importMember pm x =>
          -- `from pm import x` may bind the submodule `pm.x`, which is no class.
          if p.modules.contains s!"{pm}.{x}" then pure .unresolved
          else if p.modules.contains pm then resolveNameM p fuel pm x else pure (outsideMember pm x)
        | .assign v => resolveExprM p fuel m {} v
        | _ => pure .unresolved
      | some #[b₁, b₂] =>
        match (p.modules.get? m).bind (ifElseValues? ·.ifBranches b₁ b₂) with
        | some (v₁, v₂) => do
          let r₁ ← resolveExprM p fuel m {} v₁
          let r₂ ← resolveExprM p fuel m {} v₂
          pure (.anyOf [r₁, r₂])
        | none => pure .unresolved
      | some _ => pure .unresolved : StateM ResolveMemo BaseRef)
    modify fun s => { s with refs := s.refs.insert (m, name) r }
    pure r

/-- What an expression in module `m` resolves to as a base (`resolveNameM`). `locals` are the
names that its enclosing function and class scopes bind; they resolve to nothing. -/
def resolveExprM (p : ProgramInfo) : Nat → String → Locals → expr SourceRange →
    StateM ResolveMemo BaseRef
  | 0, _, _, _ => pure .unresolved
  | fuel + 1, m, locals, e =>
    match e with
    | .Name _ n _ => if locals.contains n.val then pure .unresolved else resolveNameM p fuel m n.val
    | .Attribute _ (.Name _ v _) a _ =>
      if locals.contains v.val then pure .unresolved
      else match p.onlyBinding? m v.val with
        | some { source := .importModule path, .. } =>
          -- `path.a` may read the submodule `path.a`, which is no class.
          if p.modules.contains s!"{path}.{a.val}" then pure .unresolved
          else if p.modules.contains path then resolveNameM p fuel path a.val
          else pure (outsideMember path a.val)
        | _ => pure .unresolved
    | .Subscript _ v i _ => do
      if !(← bareValueM p fuel m locals v) then return .unresolved
      -- As CPython uses them as bases: `Union[X]` is `X`, `Annotated[X, …]` is `X`, and a
      -- `Union` or `Optional` of more than one class can't be a base.
      match ← resolveExprM p fuel m locals v with
      | .member mod n =>
        if mod != "typing" then pure (.member mod n)
        else if n == "Annotated" then
          match i with
          | .Tuple _ xs _ => match xs.val[0]? with
            | some x => resolveExprM p fuel m locals x
            | none => pure .unresolved
          | _ => pure (.member mod n)
        else if n == "Optional" || (n == "Union" && i matches .Tuple ..) then pure .unresolved
        else if n == "Union" then resolveExprM p fuel m locals i
        else pure (.member mod n)
      | r => pure r
    -- In each world, the base is one of the two classes.
    | .IfExp _ _ x y => do
      let rx ← resolveExprM p fuel m locals x
      let ry ← resolveExprM p fuel m locals y
      pure (.anyOf [rx, ry])
    | _ => pure .unresolved

end

/-- `resolveNameM` with a memo of its own. -/
def resolveName (p : ProgramInfo) (fuel : Nat) (m name : String) : BaseRef :=
  (resolveNameM p fuel m name).run' {}

/-- `bareValueM` with a memo of its own. -/
def bareValue (p : ProgramInfo) (fuel : Nat) (m : String) (locals : Locals)
    (e : expr SourceRange) : Bool :=
  (bareValueM p fuel m locals e).run' {}

/-- `resolveExprM` with a memo of its own. -/
def resolveExpr (p : ProgramInfo) (fuel : Nat) (m : String) (locals : Locals)
    (e : expr SourceRange) : BaseRef :=
  (resolveExprM p fuel m locals e).run' {}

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

/-- Whether a base may be a builtin collection, other than through a program class. An unresolved
base is `computed-base`'s rejection. -/
def isCollectionRef : BaseRef → Bool
  | .builtin n => builtinCollections.contains n
  | .member m n =>
    (m == "typing" && typingCollections.contains n) ||
      (m == "collections" && collectionsCollections.contains n)
  | .cls _ | .outside .. | .unresolved => false
  | .oneOf cs => cs.attach.any fun ⟨c, _⟩ => isCollectionRef c

/-- Whether a base may be a metaclass, other than through a program class. An unresolved base is
`computed-base`'s rejection. -/
def isMetaclassRef : BaseRef → Bool
  | .builtin n => n == "type"
  | .member m n => (m == "abc" && n == "ABCMeta") || (m == "enum" && (n == "EnumMeta" || n == "EnumType"))
  | .cls _ | .outside .. | .unresolved => false
  | .oneOf cs => cs.attach.any fun ⟨c, _⟩ => isMetaclassRef c

/-- The program classes that a base may be, by their keys. -/
def BaseRef.classKeys : BaseRef → List String
  | .cls k => [k]
  | .builtin _ | .member .. | .outside .. | .unresolved => []
  | .oneOf cs => cs.attach.flatMap fun ⟨c, _⟩ => c.classKeys

/-- Whether every candidate of a base is a class that the rules know: a program class, a builtin
or a member of a module of `knownBaseModules`. Otherwise the base is `computed-base`'s
rejection. -/
def BaseRef.resolvable : BaseRef → Bool
  | .cls _ | .builtin _ | .member .. => true
  | .outside .. | .unresolved => false
  | .oneOf cs => !cs.isEmpty && cs.attach.all fun ⟨c, _⟩ => c.resolvable

/-- Whether a candidate of a base is neither a program class nor `object`: a builtin class, a member
of a module, e.g. a PySpec model class, or a base that the pass doesn't resolve. -/
def BaseRef.leavesProgram : BaseRef → Bool
  | .cls _ => false
  | .builtin n => n != "object"
  | .member .. | .outside .. | .unresolved => true
  | .oneOf cs => cs.attach.any fun ⟨c, _⟩ => c.leavesProgram

/-- The program classes that the classes in `todo` may derive from, in some world, themselves
included, by a depth-first search that spends one unit of fuel per class. `none` if the fuel runs
out. -/
def ancestors (p : ProgramInfo) (fuel : Nat) (todo : List String) (seen : Std.HashSet String) :
    Option (Std.HashSet String) :=
  match todo with
  | [] => some seen
  | k :: rest =>
    if seen.contains k then ancestors p fuel rest seen
    else match fuel with
      | 0 => none
      | fuel + 1 =>
        let next := (((p.classes.get? k).map (·.bases.toList)).getD []).flatMap (·.classKeys)
        ancestors p fuel (next ++ rest) (seen.insert k)
termination_by (fuel, todo.length)

/-- Whether class `key` may derive from a base for which `pred` holds. `true` when the search's
fuel runs out, which rejects. -/
def derivesFrom (p : ProgramInfo) (pred : BaseRef → Bool) (key : String) : Bool :=
  match ancestors p (p.classes.size + 1) [key] {} with
  | none => true
  | some anc => anc.toList.any fun k => ((p.classes.get? k).map (·.bases.any pred)).getD false

/-! ## Attribute writes -/

/-- The attribute name that a call of `__setattr__` or `__delattr__` writes, as
`C.__setattr__(o, "x", v)` or the bound `o.__setattr__("x", v)`, also through `getattr`
(`calleeView`): `some (some n)` for a literal name, `some none` for a computed one, and `none` if
the call is not one of these. The second component says whether the call deletes. The rules read
`setattr` and `delattr` as attribute nodes (`attrAccessNode?`). -/
def attrWrite? : expr SourceRange → Option (Option String × Bool)
  | .Call _ f args kws => match calleeView f with
    | .Attribute _ _ a _ =>
      let lit (i : Nat) : Option String :=
        if kws.val.isEmpty && args.val.all (fun | .Starred .. => false | _ => true) then
          (args.val[i]?).bind strLit?
        else none
      if a.val == "__setattr__" then some (lit (if args.val.size == 3 then 1 else 0), false)
      else if a.val == "__delattr__" then some (lit (if args.val.size == 2 then 1 else 0), true)
      else none
    | _ => none
  | _ => none

/-- The builtin classes whose call gives a builtin value, which has no attribute that a program
may write: the builtin collections, the scalar types, `object` and the builtin exceptions. -/
def builtinValueClasses : List String :=
  builtinCollections ++ ["int", "float", "complex", "bool", "range", "slice", "object"] ++
    builtinExceptions

/-- What builtin value the expression `e` of module `m` is, by its syntax alone: a literal, a
display, a comprehension, an f-string, a `lambda`, or the result of a call of a class of
`builtinValueClasses`. `locals` are the names of the enclosing scopes. -/
def builtinValueExpr? (p : ProgramInfo) (fuel : Nat) (m : String) (locals : Locals) :
    expr SourceRange → Option String
  | .Constant .. => some "a literal"
  | .List .. | .Tuple .. | .Set .. | .Dict .. => some "a display"
  | .ListComp .. | .SetComp .. | .DictComp .. | .GeneratorExp .. => some "a comprehension"
  | .JoinedStr .. => some "an f-string"
  | .Lambda .. => some "a lambda"
  | .Call _ f _ _ => match resolveExpr p fuel m locals f with
    | .builtin n => if builtinValueClasses.contains n then some s!"the result of {n}(…)" else none
    | _ => none
  | _ => none

/-- What builtin value the receiver `e` of a write in module `m` is, for the write rules: one that
`builtinValueExpr?` shows, or a name of the module that a single statement binds to one. `none`
when the syntax doesn't show it; first-write-after-init covers such a receiver. `locals` are the
names of the enclosing scopes, which a module's binding doesn't reach. -/
def builtinValue? (p : ProgramInfo) (fuel : Nat) (m : String) (locals : Locals)
    (e : expr SourceRange) : Option String :=
  match e with
  | .Name _ x _ =>
    if locals.contains x.val then none
    else match p.onlyBinding? m x.val with
      | some { source := .assign v, .. } => builtinValueExpr? p fuel m {} v
      | _ => none
  | e => builtinValueExpr? p fuel m locals e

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

/-- Why a write of attribute `name` through a receiver that resolves to `ref` is rejected, when
some candidate of `ref` is a class or a library object: as `metaclass` for `mro` on a metaclass,
and as `rigid-shapes` otherwise, with the end of the message. `none` when every candidate is
unresolved, which `checkAttrWrite` decides. -/
def classWriteRule (p : ProgramInfo) (name : String) : BaseRef → Option (Rule × String)
  | .cls key =>
    if name == "mro" && derivesFrom p isMetaclassRef key then some (.metaclass, "written")
    else some (.rigidShapes, "written after the class statement")
  | .outside .. | .member .. | .builtin _ => some (.rigidShapes, "written on a library or builtin object")
  | .unresolved => none
  | .oneOf cs => cs.attach.findSome? fun ⟨c, _⟩ => classWriteRule p name c

/-- Whether every class that `ref` may be is a program class. -/
def BaseRef.isProgramClass : BaseRef → Bool
  | .cls _ => true
  | .oneOf cs => !cs.isEmpty && cs.attach.all fun ⟨c, _⟩ => c.isProgramClass
  | _ => false

/-- The rejections of one attribute write: of attribute `name` on the receiver `base` (a name,
if it is one), which resolves to `ref`. A class's members are fixed by its class statement
(SHAPE-1 of docs/PyHardInputRestrictions.md), and so are the class graph's links (SHAPE-3). -/
def checkAttrWrite (m : String) (p : ProgramInfo) (locals : Locals)
    (base : Option String) (ref : BaseRef) (name : String) (isDel : Bool) (r : SourceRange)
    (text : String) : Array Rejection :=
  let rej rule message : Rejection := { rule, module := m, message, range := r }
  -- CPython calls an object's `keys` for `f(**o)`, `dict(o)` and `d.update(o)`, which the rules
  -- don't model, so no write may bind it. A write by a computed name is the analysis-based rule
  -- `computed-attribute-name`.
  (if name == "keys" && !isDel then
    #[rej .keysBinding s!"{text} written: CPython calls keys for f(**o), dict(o) and d.update(o)"]
  else #[]) ++
  if name == "__class__" || name == "__bases__" || name == "__mro__" then
    #[rej .frozenClassGraph s!"{text} written"]
  else if isDel then #[rej .rigidShapes s!"del {text}"]
  else match classWriteRule p name ref with
    | some (rule, what) => #[rej rule s!"{text} {what}"]
    | none => match base.map (receiverOf p m locals) with
      | some .fn => #[rej .rigidShapes s!"{text} written after the def"]
      | _ => #[]

/-- The rejections for object shapes and the class graph, over one module's nodes. A write
through a receiver that the syntax doesn't decide, e.g. `self.x` or `cls.x`, is left to the
analysis-based rule `firstWriteAfterInit`. -/
def checkShapes (p : ProgramInfo) (mi : ModuleInfo) : Array Rejection := Id.run do
  let m := mi.name
  let ns := mi.nodes
  let locals := enclosingLocals ns mi.scopes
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
          checkAttrWrite m p l base (resolveExpr p fuel m l v) a.val isDel r text ++
            -- A builtin value has no attribute that a program may write.
            if isDel then #[] else
            ((builtinValue? p fuel m l v).map fun what =>
              rej .rigidShapes r s!"{text} written on {what}").toArray)
      else if (a.val == "__setattr__" || a.val == "__delattr__") && !isCallee r then
        out := out.push (rej .rigidShapes r s!"{text} used as a value")
      else if a.val == "__mro__" then
        -- The rules model `__mro__` only on a program class.
        if !(resolveExpr p fuel m loc v).isProgramClass then
          out := out.push (rej .unmodelledDunder r s!"{text} on a receiver that isn't a program class")
    | .expr (.Name r x ctx) =>
      if !isWrite ctx && (x.val == "setattr" || x.val == "delattr") && !isCallee r then
        out := out.push (rej .rigidShapes r s!"{x.val} used as a value")
    | .expr call@(.Call r _ args _) =>
      -- The attribute nodes stand for `setattr(…)` and `delattr(…)` with a literal name; these
      -- rules add the `__setattr__` and `__delattr__` forms, and the writes by a computed name.
      let viaDunder := match call with
        | .Call _ f _ _ => (calleeView f matches .Attribute ..)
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
        out := out ++ once (ls.flatMap fun l =>
          checkAttrWrite m p l base ((recv.map (resolveExpr p fuel m l)).getD .unresolved) a isDel r
            text ++
            if isDel then #[] else
            ((recv.bind (builtinValue? p fuel m l)).map fun what =>
              rej .rigidShapes r s!"{text} written on {what}").toArray)
        -- A literal dunder name is a write of that dunder.
        if viaDunder && isDunder a && a != "__class__" && a != "__bases__" && a != "__mro__" then
          out := out.push (match dunderAttrDenied a with
            | some rule => rej rule r s!"{text} written"
            | none => match a with
              | "__del__" => rej .finalization r s!"{text} written"
              | "__instancecheck__" | "__subclasscheck__" => rej .mroBypass r s!"{text} written"
              | _ => rej .unmodelledDunder r s!"{text} written")
      | none => pure ()
      -- A write by a computed name to a class or a function writes its attribute, whatever the
      -- name; on another receiver it is the analysis-based rule `computed-attribute-name`.
      match attrCall? call with
      | some { kind := .write, name := none, receiver := some recv, .. } =>
        let base := match recv with
          | .Name _ x _ => some x.val
          | _ => none
        out := out ++ once ((views loc recv).flatMap fun l =>
          checkAttrWrite m p l base (resolveExpr p fuel m l recv) "…" false r
            s!"{base.getD "…"}.… (setattr with a computed name)")
      | _ => pure ()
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

/-- Whether binding `b` of a scope whose body is `body` is made before position `pos` on every
path that reaches `pos`: by a statement of the body that isn't a compound statement and that ends
before `pos`. -/
def boundBefore (body : Array (stmt SourceRange)) (b : Binding) (pos : Nat) : Bool :=
  body.any fun s => (compoundKind? s).isNone && within b.range s.ann && s.ann.stop.byteIdx ≤ pos

/-- Whether binding `b` of a scope whose body is `body` is made by a statement of the body that
isn't a compound statement. -/
def boundAtTopLevel (body : Array (stmt SourceRange)) (b : Binding) : Bool := Id.run do
  -- The statements are in source order and don't overlap: a binary search finds the last one
  -- that starts at or before the binding, the only one that may hold it.
  let start := b.range.start.byteIdx
  let mut lo := 0
  let mut hi := body.size
  for _ in [0:body.size + 1] do
    if lo + 1 ≥ hi then break
    let mid := (lo + hi) / 2
    if (body[mid]?).any (·.ann.start.byteIdx ≤ start) then lo := mid else hi := mid
  return (body[lo]?).any fun s => (compoundKind? s).isNone && within b.range s.ann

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

/-- Whether `e` is a literal value of `__slots__`: a string, or a tuple or list of strings. -/
def isLiteralSlots : expr SourceRange → Bool
  | .Tuple _ es _ | .List _ es _ => es.val.all (strLit? · |>.isSome)
  | e => (strLit? e).isSome

/-- Whether statement `s` of a class body binds `__slots__` only by assigning it a literal value:
`__slots__ = …` or `__slots__: T = …`, whose targets are names. -/
def bindsLiteralSlots : stmt SourceRange → Bool
  | .Assign _ targets v _ =>
    targets.val.all (fun | .Name .. => true | _ => false) && isLiteralSlots v
  | .AnnAssign _ (.Name ..) _ v _ => v.val.any isLiteralSlots
  | _ => false

/-- The expressions that name the class of base `b`: `b` itself, or each branch of a conditional
base, e.g. `dict[str, int]` and `list[int]` in `dict[str, int] if c else list[int]`. -/
def baseHeads : expr SourceRange → List (expr SourceRange)
  | .IfExp _ _ t e => baseHeads t ++ baseHeads e
  | b => [b]

/-- The arguments of a subscript `v[i]`: the elements of `i` if it is a tuple display, else `i`. -/
def subscriptArgs : expr SourceRange → Array (expr SourceRange)
  | .Tuple _ es _ => es.val
  | i => #[i]

/-- The number of arguments that the typing alias `n` takes as a subscripted base: `List[T]` and
`Set[T]` take one, `Dict[K, V]` takes two. -/
def typingAliasArity : String → Option Nat
  | "List" | "Set" => some 1
  | "Dict" => some 2
  | _ => none

/-- The builtins whose subscript makes a generic alias, e.g. `dict[str, int]`, whose arguments
CPython 3.12 doesn't check. -/
def builtinGenerics : List String := ["list", "dict", "set", "frozenset", "tuple", "type"]

/-- Whether `a`, where `resolve` says what a name stands for and `bare` whether it surely isn't
subscripted already (`bareValue`), is an argument of `List[a]`, `Set[a]` or `Dict[a, b]` as a base
that the rules admit: a program class, a builtin other than a name that starts with `_`
(`__doc__` is a str, which typing reads as a forward reference), `None`, or a subscript of a
builtin of `builtinGenerics` that isn't subscripted already. CPython 3.12's typing accepts each of
them, and refuses e.g. `Union` or `ClassVar[int]`. -/
def typeArgument (resolve : expr SourceRange → BaseRef) (bare : expr SourceRange → Bool) :
    expr SourceRange → Bool
  | .Constant _ (.ConNone _) _ => true
  | .Subscript _ v _ _ => bare v && match resolve v with
    | .builtin x => builtinGenerics.contains x
    | _ => false
  | a@(.Name ..) | a@(.Attribute ..) => match resolve a with
    | .cls _ => true
    | .builtin x => !x.startsWith "_"
    | _ => false
  | _ => false

/-- Why the rules don't admit `h`, an expression that names the class of a base (`baseHeads`), as
a subscripted base, where `resolve` says what a name stands for, and `bare` whether it surely
isn't subscripted already (`bareValue`). A subscript is admitted in two forms, whose class
CPython 3.12 creates as `classWorld` models it: `dict[…]`, `list[…]` or `set[…]`, whose arguments
CPython doesn't check, and `List[T]`, `Set[T]` or `Dict[K, V]`, with the number of arguments of
`typingAliasArity`, each a `typeArgument`, in both forms of a head that isn't subscripted already.
Any other subscript is rejected: CPython fails to create e.g. `P[int]` for a program class `P`,
`List[int][str]`, `B[str]` after `B = List[int]`, `Dict[int]` and `List[Union]`, and the rules
don't admit the type arguments of other classes yet, e.g. of `tuple[int]`, `frozenset[int]` or
`Tuple[int, int]`. -/
def subscriptedBaseProblem? (resolve : expr SourceRange → BaseRef) (bare : expr SourceRange → Bool) :
    expr SourceRange → Option String
  | .Subscript _ v i _ =>
    if !bare v then
      some "a subscript of a value that may be subscripted already, e.g. B[str] after B = List[int]"
    else match resolve v with
    | .builtin x =>
      if ["dict", "list", "set"].contains x then none
      else some s!"{x}[…], a subscripted builtin other than dict, list or set"
    | .member "typing" n => match typingAliasArity n with
      | some k =>
        let args := subscriptArgs i
        if args.size != k then
          some s!"{n}[…] with {args.size} argument{if args.size == 1 then "" else "s"}, where {n} takes {k}"
        else if args.all (typeArgument resolve bare) then none
        else some s!"{n}[…] with an argument that isn't a program class, a builtin, None or a subscripted builtin generic"
      | none => some s!"{n}[…], a subscripted typing member other than List, Set or Dict"
    | _ => some "a subscript of something other than dict, list, set, List, Set or Dict"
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
      -- `__slots__` names the instance's attributes, so only a literal value may bind it. A slot
      -- named `__dict__` gives each instance a namespace that writes may grow.
      let slots := (bindings s).filter (·.name == "__slots__")
      if !slots.isEmpty then
        if !bindsLiteralSlots s then
          for b in slots do
            out := out.push (rej .classNamespace b.range s!"__slots__ of class {cls} that isn't literal strings")
        else if (walkStmt #[] s).any (fun | .expr e => strLit? e == some "__dict__" | _ => false) then
          out := out.push (rej .rigidShapes s.ann s!"__slots__ of class {cls} that names __dict__")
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
  | .oneOf cs => cs.attach.flatMap fun ⟨c, _⟩ => collectionOrigins c
  | _ => []

/-- Whether a class statement passes `metaclass=` or `**` arguments. -/
def hasMetaclassKeyword (kws : Ann (Array (keyword SourceRange)) SourceRange) : Bool :=
  kws.val.any fun kw => match kw with
    | .mk_keyword _ k _ => match k.val with
      | none => true
      | some k => k.val == "metaclass"

/-- Whether builtin `n` is an exception class of CPython 3.12. Every one of them, and nothing else
among the builtins, ends in `Error`, `Exception` or `Warning` or is one of the eight others. -/
def isBuiltinExceptionName (n : String) : Bool :=
  allBuiltinsSet.contains n &&
    (n.endsWith "Error" || n.endsWith "Exception" || n.endsWith "Warning" ||
     ["BaseException", "SystemExit", "KeyboardInterrupt", "GeneratorExit", "StopIteration",
      "StopAsyncIteration", "ExceptionGroup", "BaseExceptionGroup"].contains n)

/-- A function, class or `lambda` scope that encloses an `except` clause. -/
structure ExceptScope where
  range : SourceRange
  /-- Whether it is a function's body. -/
  isFunction : Bool
  /-- Its body's statements: empty for a `lambda`. -/
  body : Array (stmt SourceRange)
  /-- The names it binds. -/
  names : Std.HashSet String

/-- The scope that a node opens, as `except` types see it, with a function's or class's names
read from `table`, the `scopeTable` of the node's module. -/
def exceptScope? (table : ScopeTable) (n : Node) : Option ExceptScope :=
  (localScopeIn table n).map fun s => match n with
    | .stmt (.FunctionDef _ _ _ body ..) | .stmt (.AsyncFunctionDef _ _ _ body ..) =>
      { range := s.range, isFunction := true, body := body.val, names := s.names }
    | .stmt (.ClassDef _ _ _ _ body ..) =>
      { range := s.range, isFunction := false, body := body.val, names := s.names }
    | _ => { range := s.range, isFunction := false, body := #[], names := s.names }

/-- For each `try` statement among `ns`, its index and the scopes that enclose it, outermost
first, by one pass with a stack of open scopes. `table` is the module's `scopeTable`. -/
def tryScopes (ns : Array Node) (table : ScopeTable := scopeTable ns) :
    Array (Nat × Array ExceptScope) := Id.run do
  let mut stack : Array ExceptScope := #[]
  let mut out := #[]
  for (n, i) in ns.zipIdx do
    let r := match n with
      | .stmt s => s.ann
      | .expr e => e.ann
    -- Each pop removes one scope, so the loop runs at most once per scope, and once more per node.
    for _ in [0:stack.size] do
      if stack.back?.any fun s => s.range.stop.byteIdx ≤ r.start.byteIdx then
        stack := stack.pop
      else break
    match n with
    | .stmt (.Try ..) | .stmt (.TryStar ..) => out := out.push (i, stack)
    | _ => pure ()
    if let some s := exceptScope? table n then stack := stack.push s
  return out

/-- What an `except` type of module `mi` refers to when its clause is tested, or `.unresolved`
if it may be unbound then or bound to something else. `scopes` enclose the clause, outermost
first, and `pos` is where the type starts. A name must be bound once, before `pos`, by a
statement that isn't under a compound statement: a class statement in a function, or a binding
of the module. A module's member must be bound once at the module's top level. Names that a
function or class body stores through `global` or `nonlocal` resolve to nothing. -/
def exceptTypeRef (p : ProgramInfo) (mi : ModuleInfo) (scopes : Array ExceptScope) (pos : Nat)
    (e : expr SourceRange) : BaseRef :=
  let fuel := p.modules.fold (fun n _ mi => n + mi.nodes.size) 2
  -- A module-level name, bound once before `pos`.
  let moduleBinding? (n : String) : Option Binding :=
    if scopes.any (·.names.contains n) || mi.globalStores.contains n then none
    else match mi.scope.getD n #[] with
      | #[b] => if boundBefore mi.stmts b pos then some b else none
      | _ => none
  -- The module that `v` denotes, as a dotted name. A program module's attribute is a module only
  -- if it reads the program's submodule by that name (`ImportFacts.read`); an outside module's
  -- attribute is taken to be one.
  let rec moduleOf : expr SourceRange → Option String
    | .Name _ x _ => match moduleBinding? x.val with
      | some { source := .importModule path, .. } => some path
      | some { source := .importMember pm y, .. } =>
        if p.modules.contains s!"{pm}.{y}" && p.imports.fromRead pm y == .submodule then
          some s!"{pm}.{y}"
        else none
      | _ => none
    | .Attribute _ v a _ => (moduleOf v).bind fun q =>
      let q' := s!"{q}.{a.val}"
      if p.modules.contains q' then
        if p.imports.read mi.name pos q a.val == .submodule then some q' else none
      else if !p.modules.contains q then some q' else none
    | _ => none
  match e with
  | .Name _ n _ =>
    match scopes.reverse.find? (·.names.contains n.val) with
    | some s =>
      -- A class statement of the enclosing function, which no nested function rebinds.
      let rebound := (nodes s.body).any fun
        | .stmt (.Nonlocal _ xs) => xs.val.any (·.val == n.val)
        | _ => false
      let locals : Locals := { names := scopes.foldl (fun acc s => s.names.fold (·.insert ·) acc) {} }
      match (scopeBindings s.body (declaredLocal := s.isFunction)).filter (·.name == n.val) with
      | #[b] =>
        if s.isFunction && !rebound && boundBefore s.body b pos then
          match b.source with
          | .cls =>
            if b.decorators.all (keepsClass p fuel mi.name locals) then
              .cls s!"{mi.name}:{b.range.start.byteIdx}"
            else .unresolved
          | _ => .unresolved
        else .unresolved
      | _ => .unresolved
    | none =>
      if mi.globalStores.contains n.val then .unresolved
      else match mi.scope.getD n.val #[] with
        | #[] => if allBuiltinsSet.contains n.val then .builtin n.val else .unresolved
        | _ => if (moduleBinding? n.val).isSome then resolveName p fuel mi.name n.val else .unresolved
  | .Attribute _ v a _ =>
    match moduleOf v with
    | some q => match p.modules.get? q with
      | some qi =>
        -- `q.a` may read a submodule, which is no class.
        if p.modules.contains s!"{q}.{a.val}" then
          .unresolved
        else
        match qi.scope.getD a.val #[] with
        | #[b] =>
          if !qi.globalStores.contains a.val && boundAtTopLevel qi.stmts b then
            resolveName p fuel q a.val
          else .unresolved
        | _ => .unresolved
      | none => outsideMember q a.val
    | none => .unresolved
  | _ => .unresolved

/-- Whether an `except` type names an exception class. -/
inductive ExceptKind where
  | exception
  | notException
  /-- A member of a module outside the program that no spec declares as a class with an
  exception base. -/
  | undeclared (module name : String)

/-- Whether the base `r` is an exception class in every world: a builtin exception class,
`dataclasses.FrozenInstanceError`, a program class that `exceptions` (`surelyExceptionOf`) says is
one, or one of several such classes. -/
def surelyException (exceptions : Std.HashMap String Bool) : BaseRef → Bool
  | .cls k => exceptions.getD k false
  | .builtin n => isBuiltinExceptionName n
  | .member m n => m == "dataclasses" && n == "FrozenInstanceError"
  | .outside .. | .unresolved => false
  | .oneOf cs => !cs.isEmpty && cs.attach.all fun ⟨c, _⟩ => surelyException exceptions c

/-- Whether the `except` type that refers to `ref` names an exception class: a builtin exception
class, `dataclasses.FrozenInstanceError`, a program class that has such a base in every world
(`surelyException`), or a class that a spec declares with an exception base; for several
candidates, each of them. Whether the pass models the class is the name rules' question. -/
def exceptKind (p : ProgramInfo) : BaseRef → ExceptKind
  | .outside m n => if p.specExceptions.contains (m, n) then .exception else .undeclared m n
  | .oneOf cs =>
    let kinds := cs.attach.map fun ⟨c, _⟩ => exceptKind p c
    if kinds.isEmpty || kinds.any (· matches .notException) then .notException
    else (kinds.find? (· matches .undeclared ..)).getD .exception
  | r@(.cls _) | r@(.builtin _) | r@(.member ..) | r@.unresolved =>
    if surelyException p.exceptionClasses r then .exception else .notException

/-! ## Class creation (SHAPE-7)

A class whose bases may be one of several classes (`BaseRef.oneOf`) has one MRO in each world, a
choice of a candidate for each base. CPython 3.12 creates the class in a world only if no two of
its bases are the same class, its bases have a consistent C3 MRO, their solid bases form a chain
(`best_base` in CPython's `typeobject.c`), and, for a TypedDict, all its bases are TypedDicts or
`Generic`. The rules check these over the classes' names, after they replace each typing alias of
`typingAliasOrigins` with the classes that its `__mro_entries__` gives (`mroEntries`). They model
the layouts of the program's classes, `object`, the builtin exceptions of `builtinExceptions`,
`FrozenInstanceError`, `TypedDict`, `Generic` and the builtin collections of `builtinCollections`
(`baseWorlds`), and that a subclass of `tuple` or `bytes` takes no nonempty `__slots__`. Any other
class as a base, e.g. `int` or `bool`, is `computed-base`'s rejection
(`BaseRef.unmodelledClasses`). For such a class the rules still check the duplicates and the MRO,
where the class stands for itself followed by `object`. -/

/-- The MRO of the exception class `e` of `exceptionParent`, or of `BaseException`, by the names
of its classes, e.g. `builtins.KeyError`. -/
def exceptionMro (e : String) : List String :=
  go 8 e
where
  /-- The MRO from `e` up, within `fuel` classes. -/
  go : Nat → String → List String
    | 0, _ => []
    | fuel + 1, e =>
      (if e == "FrozenInstanceError" then "dataclasses.FrozenInstanceError" else s!"builtins.{e}") ::
        match exceptionParent e with
        | some parent => go fuel parent
        | none => ["builtins.object"]

/-- The world of `object`. -/
def objectWorld : ClassWorld := { mro := ["builtins.object"], solidMro := some ["builtins.object"] }

/-- The world of the class `n`, whose bases and layout the rules don't model. -/
def unmodelledWorld (n : String) : ClassWorld :=
  { mro := [n, "builtins.object"], solidMro := none }

/-- The world of the builtin collection `c` of `builtinCollections`: each one derives from
`object` and has a layout of its own. -/
def collectionWorld (c : String) : ClassWorld :=
  { mro := [s!"builtins.{c}", "builtins.object"], solidMro := some [s!"builtins.{c}", "builtins.object"] }

/-- The builtin collections whose subclasses CPython 3.12 creates only with an empty `__slots__`:
their instances' size varies (`tp_itemsize`). -/
def varsizeCollections : List String := ["builtins.tuple", "builtins.bytes"]

/-- The world of the exception class `e` of `exceptionParent`. -/
def exceptionWorld (e : String) : ClassWorld :=
  { mro := exceptionMro e, solidMro := some (exceptionMro (exceptionSolidBase e)) }

/-- The typing aliases that may be bases, each with its origin, the builtin class that it stands
for: `List[int]` stands for `list`. -/
def typingAliasOrigins : List (String × String) :=
  [("List", "list"), ("Dict", "dict"), ("Set", "set"), ("Tuple", "tuple")]

/-- A base of a class statement in one world of the class graph: a class, with its world, or a
typing alias of `typingAliasOrigins`, subscripted or not, with its origin's world. CPython 3.12's
`__mro_entries__` replaces the alias with its origin and `Generic` (`mroEntries`). -/
inductive BaseWorld where
  | cls (w : ClassWorld)
  | alias (origin : ClassWorld)
  deriving BEq, Inhabited

/-- The world of `typing.Generic`, which `mroEntries` adds for a typing alias. In CPython 3.12
its MRO is `Generic` and `object`, and its instances have `object`'s layout, so its solid base is
`object`. -/
def genericWorld : ClassWorld :=
  { mro := ["typing.Generic", "builtins.object"], solidMro := some ["builtins.object"] }

/-- Whether the base `b` makes the typing aliases before it leave out `Generic`: it is a typing
alias, or a class that derives from `Generic`. -/
def BaseWorld.isGeneric : BaseWorld → Bool
  | .alias _ => true
  | .cls w => w.mro.contains "typing.Generic"

/-- The classes that the bases `all` of a class statement stand for, as CPython 3.12's
`__mro_entries__` gives them, for the bases `bases` among them: a typing alias stands for its
origin, unless the origin itself is one of `all`, followed by `Generic`, unless a later base is
generic (`BaseWorld.isGeneric`). `class C(List[int], P)` has the bases `list`, `Generic` and `P`,
and `class C(List[int], list)` the bases `Generic` and `list`. -/
def mroEntries (all : List BaseWorld) : List BaseWorld → List ClassWorld
  | [] => []
  | .cls w :: rest => w :: mroEntries all rest
  | .alias o :: rest =>
    (if all.contains (.cls o) then [] else [o]) ++
      (if rest.any (·.isGeneric) then [] else [genericWorld]) ++ mroEntries all rest

/-- The worlds of the base `b`, given the worlds `worlds` of the program classes: those of each
candidate. A program class whose worlds the rules don't know stands for itself followed by
`object`. -/
def baseWorlds (worlds : Std.HashMap String ClassWorlds) : BaseRef → List BaseWorld
  | .cls k => match worlds[k]? with
    | some (.worlds ws) => ws.map .cls
    | _ => [.cls (unmodelledWorld k)]
  | .builtin n =>
    if n == "object" then [.cls objectWorld]
    else if builtinExceptions.contains n then [.cls (exceptionWorld n)]
    else if builtinCollections.contains n then [.cls (collectionWorld n)]
    else [.cls (unmodelledWorld s!"builtins.{n}")]
  | .member m n =>
    if m == "dataclasses" && n == "FrozenInstanceError" then [.cls (exceptionWorld n)]
    -- `TypedDict`'s `__mro_entries__` gives the class `typing.TypedDict`, whose MRO is its own
    -- name and `object`'s, and its metaclass makes a TypedDict class a `dict` subclass.
    else if m == "typing" && n == "TypedDict" then
      [.cls { mro := ["typing.TypedDict", "builtins.object"],
              solidMro := some ["builtins.dict", "builtins.object"], typedDict := true }]
    else match (typingAliasOrigins.lookup n).filter (fun _ => m == "typing") with
      | some o => [.alias (collectionWorld o)]
      | none => [.cls (unmodelledWorld s!"{m}.{n}")]
  | .outside m n => [.cls (unmodelledWorld s!"{m}.{n}")]
  | .unresolved => [.cls (unmodelledWorld "?")]
  | .oneOf cs => (cs.attach.flatMap fun ⟨c, _⟩ => baseWorlds worlds c).eraseDups

/-- The classes other than program classes that the base `b` may be and whose layouts and class
creation the rules don't model, e.g. `int`, `range`, `enum.Enum` or `typing.Generic` alone:
`baseWorlds` gives them no solid base. A class with such a base is `computed-base`'s rejection, so
`classWorld` decides every class that a program with no rejection has, except where a base reads
a name that nothing has bound yet, e.g. `class C(P)` before `class P`, which isn't covered yet. -/
def BaseRef.unmodelledClasses : BaseRef → List String
  | .cls _ | .outside .. | .unresolved => []
  | .oneOf cs => cs.attach.flatMap fun ⟨c, _⟩ => c.unmodelledClasses
  | b => (baseWorlds {} b).filterMap fun
    | .cls w => if w.solidMro.isNone then w.mro.head? else none
    | .alias _ => none

/-- The world of the class `k`, in a world where its bases' worlds are `bases`, or why CPython
3.12 fails to create it there. `ownSlots` says whether the class body binds `__slots__` to a
nonempty literal, which makes the class its own solid base. -/
def classWorld (k : String) (ownSlots : Bool) (bases : List ClassWorld) : Except String ClassWorld :=
  let bases := if bases.isEmpty then [objectWorld] else bases
  let isGeneric (w : ClassWorld) : Bool := w.mro.head? == some "typing.Generic"
  if bases.any (·.typedDict) then
    -- `_TypedDictMeta` creates the class with the bases `Generic`, if it is one, and `dict`.
    if bases.all fun w => w.typedDict || isGeneric w then
      .ok { mro := k :: (if bases.any isGeneric then ["typing.Generic"] else []) ++
              ["builtins.dict", "builtins.object"],
            solidMro := some ["builtins.dict", "builtins.object"], typedDict := true }
    else .error "it is a TypedDict with a base that is neither a TypedDict nor Generic"
  else
    let heads := bases.map (·.mro.headD "")
    if heads.eraseDups.length != heads.length then .error "two of its bases are the same class"
    -- CPython's C3 merge of the bases' MROs and the bases (`Dyn.Sem.C3.merge`): the class's MRO
    -- without the class.
    else match StrataPython.Dyn.Sem.C3.merge (bases.map (·.mro) ++ [heads]) [] with
      | .error _ => .error "its bases have no consistent MRO"
      | .ok tail =>
        let mro := k :: tail
        match bases.mapM (·.solidMro) with
        | none => .ok { mro, solidMro := none }
        | some solids =>
          -- The solid bases form a chain when the most derived one, whose MRO is longest, has
          -- every other one in its MRO.
          let best := solids.foldl (fun b s => if s.length > b.length then s else b) ["builtins.object"]
          if !solids.all fun s => best.contains (s.headD "") then
            .error "the instance layouts of its bases conflict"
          else match ownSlots, best.find? varsizeCollections.contains with
            | true, some v =>
              .error s!"it has a nonempty __slots__, which a subclass of {v.replace "builtins." ""} may not have"
            | _, _ => .ok { mro, solidMro := some (if ownSlots then mro else best) }

/-- The worlds of the class `k` of `classes`, after those of the classes that its bases may be,
memoized in the state. A class with a base that the rules can't resolve (`computed-base`), or
that its own bases reach, on a cycle, is `unknown` there. `fuel` bounds the depth of the walk;
running out gives `unknown`. -/
def classWorldsOf (classes : Std.HashMap String ClassInfo) :
    Nat → String → StateM (Std.HashMap String ClassWorlds) ClassWorlds
  | 0, _ => pure .unknown
  | fuel + 1, k => do
    if let some w := (← get)[k]? then return w
    let some c := classes[k]? | return .unknown
    modify (·.insert k .unknown)
    for b in c.bases do
      for k' in b.classKeys do
        let _ ← classWorldsOf classes fuel k'
    let lists := c.bases.toList.map (baseWorlds (← get))
    let r : ClassWorlds :=
      if !c.bases.all (·.resolvable) then .unknown
      else if lists.foldl (· * ·.length) 1 > 4 then .tooMany
      else
        let combos := lists.foldr (fun ws acc => ws.flatMap fun w => acc.map (w :: ·)) [[]]
        let ownSlots := c.slots.any (!·.isEmpty)
        match combos.mapM (fun bs => classWorld k ownSlots (mroEntries bs bs)) with
        | .error why => .fails why
        | .ok ws => .worlds ws.eraseDups
    modify (·.insert k r)
    return r

/-- Whether the class `k` of `classes` is an exception class in every world: whether one of its
bases is one in every world (`surelyException`), after the classes that its bases may be,
memoized in the state. A class on a cycle isn't. `fuel` bounds the depth of the walk; running out
gives `false`. -/
def surelyExceptionOf (classes : Std.HashMap String ClassInfo) :
    Nat → String → StateM (Std.HashMap String Bool) Bool
  | 0, _ => pure false
  | fuel + 1, k => do
    if let some b := (← get)[k]? then return b
    let some c := classes[k]? | return false
    modify (·.insert k false)
    for b in c.bases do
      for k' in b.classKeys do
        let _ ← surelyExceptionOf classes fuel k'
    let r := c.bases.any (surelyException (← get))
    modify (·.insert k r)
    return r

/-! ## Class statements -/

/-- The rejections for one module's class statements and `except` types. -/
def checkClasses (p : ProgramInfo) (mi : ModuleInfo) : Array Rejection := Id.run do
  let m := mi.name
  let rej rule r message : Rejection := { rule, module := m, message, range := r }
  let mut out : Array Rejection := #[]
  -- An `except` type is evaluated when its clause is tested, so it may only name classes.
  for (i, scopes) in tryScopes mi.nodes mi.scopes do
    let handlers := match mi.nodes[i]? with
      | some (.stmt (.Try _ _ hs _ _)) | some (.stmt (.TryStar _ _ hs _ _)) => hs.val
      | _ => #[]
    for h in handlers do
      let .ExceptHandler _ ty _ _ := h
      if let some t := ty.val then
        let parts := match t with
          | .Tuple _ es _ => es.val
          | e => #[e]
        let kinds := parts.map fun e => exceptKind p (exceptTypeRef p mi scopes t.ann.start.byteIdx e)
        if kinds.any (fun | .notException => true | _ => false) then
          out := out.push (rej .exceptClause t.ann "an except type that may not name an exception class when its clause is tested")
        else
          for k in kinds do
            -- A member that no spec or allowlist admits is the name rules' rejection.
            if let .undeclared mod name := k then
              if p.specMembers.contains (mod, name) || (admittedMembers? mod).any (·.contains name) then
                out := out.push (rej .unmodelledMember t.ann
                  s!"{mod}.{name} in an except type, which no spec declares as a class with an exception base")
  -- As `moduleClasses` resolves the bases.
  let fuel := mi.nodes.size + 1
  for (n, loc) in mi.nodes.zip (enclosingLocals mi.nodes mi.scopes) do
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
          -- `resolveExpr` reads a subscripted base as its head, so a subscript is admitted only in
          -- the forms that CPython creates as the head (`subscriptedBaseProblem?`).
          let subscripts := (baseHeads b).filterMap fun h =>
            (subscriptedBaseProblem? (resolveExpr p fuel m loc) (bareValue p fuel m loc) h).map (h.ann, ·)
          for (hr, why) in subscripts do
            out := out.push (rej .computedBase hr s!"a subscripted base of class {name.val}: {why}")
          -- A subscript that the rule above rejects may resolve to nothing too; one message is enough.
          if !ref.resolvable && subscripts.isEmpty then
            out := out.push
              (rej .computedBase b.ann s!"a base of class {name.val} that the pass can't resolve")
          for n in ref.unmodelledClasses do
            out := out.push (rej .computedBase b.ann s!"the base {n.replace "builtins." ""} of class {name.val}, whose layout and class creation the rules don't model")
        match p.worlds[c.key]? with
        | some .tooMany =>
          out := out.push (rej .computedBase r s!"the bases of class {name.val}, which have more than 4 possible MROs")
        | some (.fails why) =>
          out := out.push (rej .classCreation r s!"class {name.val}, which CPython 3.12 fails to create in some world: {why}")
        | _ => pure ()
        -- CPython 3.12 checks that each `__slots__` entry is an identifier, and that the class body
        -- binds no name that is the entry's mangled name, `__slots__` included.
        for ((e, er) : String × SourceRange) in c.slots.getD #[] do
          if !isIdentifier e then
            let why := if e.all (fun ch : Char => ch.toNat < 128) then "which isn't an identifier: CPython 3.12 raises TypeError"
              else "which has a character that isn't ASCII, and the rule knows ASCII identifiers only"
            out := out.push (rej .classCreation er s!"the __slots__ entry \"{e}\" of class {name.val}, {why}")
          else if c.ownNames.contains (mangle name.val e) then
            out := out.push (rej .classCreation er s!"the __slots__ entry \"{e}\" of class {name.val}, which its body binds too: CPython 3.12 raises ValueError")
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
        -- An instance of a class whose MRO holds a builtin class other than `object`, or a model
        -- class, may pass a parameter of a model callable that takes any argument, e.g. a `str`
        -- (`model-callbacks`), so no program class of its MRO may define `__call__`: the library
        -- could call the instance.
        match ancestors p (p.classes.size + 1) [c.key] {} with
        | none =>
          if c.bindings.any (·.1 == "__call__") then
            out := out.push (rej .mroBypass r s!"__call__ in class {name.val}, whose hierarchy the pass can't follow")
        | some anc =>
          let outside := anc.toList.any fun k => (p.classes.get? k).any (·.bases.any (·.leavesProgram))
          if outside then
            for k in anc.toList do
              if let some a := p.classes.get? k then
                for (meth, mr) in a.bindings do
                  if meth == "__call__" then
                    let who := if a.name == name.val then s!"class {name.val}"
                      else s!"class {a.name}, which {name.val} inherits"
                    let message := s!"__call__ in {who}, while the MRO of {name.val} holds a builtin class other than object or a model class: an instance of {name.val} may pass a parameter of a PySpec model callable that takes, e.g., a str, and the library may call it"
                    out := out.push { rule := .mroBypass, module := a.module, range := mr, message }
  return out

/-- The rejections of module `mi`'s globals that code running after the module's own statements
may change, which POMAD §4.9 forbids: it fixes the set of a module's globals. That code is a
function's body, or a class body in a function. Such a body may not delete a global it declares,
and, in a module that another program module imports, it may not bind a global that the module's
own statements don't bind. -/
def checkLateGlobals (mi : ModuleInfo) (imported : Bool) : Array Rejection :=
  let functions := outermost <| mi.nodes.filterMap fun
    | n@(.stmt (.FunctionDef ..)) | n@(.stmt (.AsyncFunctionDef ..)) => innerScope? n
    | _ => none
  mi.nodes.flatMap fun n =>
    let scope := match n with
      | .stmt (.FunctionDef _ name _ body ..) | .stmt (.AsyncFunctionDef _ name _ body ..) =>
        some (s!"function {name.val}", body.val, true)
      | .stmt (.ClassDef r name _ _ body ..) =>
        if withinAny functions r then some (s!"class {name.val}", body.val, false) else none
      | _ => none
    match scope with
    | none => #[]
    | some (kind, body, isFunction) =>
      let globals := (mi.scopes.names body).globals
      if globals.isEmpty then #[] else
      let ns := nodes body
      let inner := outermost (ns.filterMap innerScope?)
      -- `del g`, and `except … as g`, which deletes `g` when the clause ends.
      let deleted := ns.flatMap fun
        | .expr (.Name r x (.Del _)) =>
          if globals.contains x.val && !withinAny inner r then #[(x.val, r)] else #[]
        | .stmt (.Try _ _ hs _ _) | .stmt (.TryStar _ _ hs _ _) => hs.val.filterMap fun
          | .ExceptHandler r _ x _ => x.val.bind fun x =>
            if globals.contains x.val && !withinAny inner r then some (x.val, r) else none
        | _ => #[]
      let deletions := deleted.map fun (x, r) =>
        ({ rule := .rigidShapes, module := mi.name, range := r,
           message := s!"global {x} deleted in {kind}" } : Rejection)
      let bound := if !imported then #[] else
        (scopeBindings body (declaredLocal := isFunction)).filterMap fun b =>
          if globals.contains b.name && !mi.scope.contains b.name &&
              !deleted.any (·.2.start.byteIdx == b.range.start.byteIdx) then
            some { rule := .rigidShapes, module := mi.name, range := b.range,
                   message := s!"global {b.name} bound in {kind} but not by the module's own statements" }
          else none
      deletions ++ bound

/-- The rejections of module `mi`'s statements that delete one of its globals, e.g. `del x` at the
module level, which POMAD §4.9 forbids: it fixes the set of a module's globals. A `del` inside a
function or class body deletes a local, or a global that `checkLateGlobals` decides. A
module-level `except E as e` deletes the global `e` when the clause ends, so it is rejected when
the module reads `e` outside the bodies of the handlers that bind it: at the module level, in a
nested scope whose own names don't hold `e`, e.g. a function that declares `global e` or reads `e`
as a free name, or in a class's body that binds `e` too, which may still read the module's `e`
(`LOAD_NAME`). A module-level read counts as inside a handler's body only if no other handler
that binds `e` and lies in that body has ended before the read, or shares a loop in that body with
the read: that handler deletes `e` when it ends. -/
def checkModuleDeletes (mi : ModuleInfo) : Array Rejection := Id.run do
  let inner := outermost (mi.nodes.filterMap innerScope?)
  let deletes := mi.nodes.filterMap fun
    | .expr (.Name r x (.Del _)) =>
      if withinAny inner r then none
      else some { rule := .rigidShapes, module := mi.name, range := r,
                  message := s!"global {x.val} deleted by the module's own statements" }
    | _ => none
  -- The module-level handlers that bind a name, with their bodies, by the name.
  let handlers : Std.HashMap String (Array (SourceRange × SourceRange)) :=
    mi.nodes.foldl (fun acc n => match n with
      | .stmt s@(.Try _ _ hs _ _) | .stmt s@(.TryStar _ _ hs _ _) =>
        if withinAny inner s.ann then acc
        else hs.val.foldl (fun acc h => match h with
          | .ExceptHandler r _ x body => match x.val, blockRange? body.val with
            | some x, some b => acc.alter x.val (·.getD #[] |>.push (r, b))
            | _, _ => acc) acc
      | _ => acc) {}
  if handlers.isEmpty then return deletes
  -- The module-level loops.
  let loops : Array SourceRange := mi.nodes.filterMap fun
    | .stmt s@(.For ..) | .stmt s@(.AsyncFor ..) | .stmt s@(.While ..) =>
      if withinAny inner s.ann then none else some s.ann
    | _ => none
  -- Whether the module-level read at `r` sees the binding of a handler of `hs` (each a handler's
  -- range and its body's): `r` lies in the body of one whose nested handlers of the same name
  -- haven't ended before `r` and share no loop of that body with `r`.
  let insideHandler (hs : Array (SourceRange × SourceRange)) (r : SourceRange) : Bool :=
    hs.any fun (h, b) => within r b && !hs.any fun (h', _) =>
      h' != h && within h' b &&
        (h'.stop.byteIdx ≤ r.start.byteIdx ||
          loops.any fun l => within l b && within h' l && within r l)
  -- The names among them that the module reads outside those bodies, by one pass with a stack of
  -- the open scopes (`localScopeIn`), each with whether it is a class's body: a read in a nested
  -- scope counts when the innermost scope that encloses it doesn't bind the name, or when that
  -- scope is a class's body, whose read of a name that the class binds may still get the module's
  -- binding (`LOAD_NAME`).
  let mut stack : Array (LocalScope × Bool) := #[]
  let mut read : Std.HashSet String := {}
  for n in mi.nodes do
    let r := match n with
      | .stmt s => s.ann
      | .expr e => e.ann
    for _ in [0:stack.size] do
      if stack.back?.any (·.1.range.stop.byteIdx ≤ r.start.byteIdx) then stack := stack.pop
      else break
    if let .expr (.Name nr x (.Load _)) := n then
      if let some hs := handlers[x.val]? then
        let owner := stack.toList.reverse.find? (·.1.encloses nr)
        let free : Bool := owner.elim (!insideHandler hs nr) fun (s, isClass) =>
          !s.names.contains x.val || (isClass && !insideHandler hs nr)
        if free then read := read.insert x.val
    if let some s := localScopeIn mi.scopes n then
      stack := stack.push (s, n matches .stmt (.ClassDef ..))
  let deleted := handlers.fold (fun acc x hs =>
    if read.contains x then acc ++ hs.map fun (r, _) =>
      ({ rule := .rigidShapes, module := mi.name, range := r,
         message := s!"global {x} deleted when its except clause ends, and read outside the handlers that bind it" } : Rejection)
    else acc) #[]
  return deletes ++ deleted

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
      let slots := body.val.findSome? slotEntries?
      let key := s!"{mi.name}:{r.start.byteIdx}"
      let info : ClassInfo :=
        { key, module := mi.name, name := name.val, range := r, bases := refs, ownNames := own,
          bindings, slots }
      out := out.push info
      if loc.isEmpty then out := out.push { info with key := s!"{mi.name}:{name.val}" }
  return out

/-- The names that a module of nodes `ns` deletes, or declares `global`, anywhere. -/
def unstableNames (ns : Array Node) : Std.HashSet String :=
  ns.foldl (fun s n => match n with
    | .stmt (.Global _ xs) => xs.val.foldl (fun s x => s.insert x.val) s
    | .stmt (.Delete _ ts) => ts.val.foldl (fun s t => match t with
      | .Name _ x _ => s.insert x.val
      | _ => s) s
    | _ => s) {}

/-- The class rules' view of a program. Bases resolve without the class table, which
resolution doesn't need. -/
def programInfo (modules : Array ModuleInfo) (specMembers specExceptions : Std.HashSet (String × String) := {})
    (modelClasses : Std.HashMap (String × String) (Option String) := {})
    (modelModules : Std.HashSet String := {}) (specs : List (String × List String) := [])
    (modelAliases modelValues : Std.HashSet (String × String) := {}) :
    ProgramInfo :=
  let p0 : ProgramInfo := { modules := modules.foldl (fun m mi => m.insert mi.name mi) {},
                            classes := {}, specMembers, specExceptions, modelClasses, modelModules,
                            modelAliases, modelValues
                            imports := .ofModules (modules.map fun mi => (mi.name, mi.stmts)) specs }
  let classes := modules.foldl (fun m mi => (moduleClasses p0 mi).foldl
    (fun m c => m.insert c.key c) m) {}
  let subclasses := classes.fold (fun m _ c =>
    if c.key != s!"{c.module}:{c.name}" then m
    else c.bases.foldl (fun m b => b.classKeys.foldl (fun m bk =>
      m.alter bk (·.getD #[] |>.push (c.module, c.name))) m) m) {}
  let keys := classes.fold (fun acc k _ => acc.push k) #[]
  let worlds := keys.foldl (fun st k => ((classWorldsOf classes (classes.size + 1) k).run st).2) {}
  let exceptionClasses := keys.foldl (fun st k =>
    ((surelyExceptionOf classes (classes.size + 1) k).run st).2) {}
  let unstable := modules.foldl (fun m mi => m.insert mi.name (unstableNames mi.nodes)) {}
  { p0 with classes, subclasses, worlds, exceptionClasses, unstable }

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


/-- The names that PyLate v0 reads by their spelling in an annotation (`parseAnn`,
`annAtomTags`), whatever the program binds them to: e.g. after `List = str`, it reads `x: List`
as a list. -/
def pyLateSpelledNames : List String :=
  ["Any", "Optional", "Union", "Required", "NotRequired", "ReadOnly", "Annotated", "Literal", "List",
   "Dict", "Set", "Tuple", "TypedDict", "NoneType", "NotImplementedType", "typing"]

/-- Whether binding `b` binds a name of `pyLateSpelledNames` to what PyLate v0 reads it as: the
member of `typing` of that name, or the module `typing`. -/
def bindsSpelledName (b : Binding) : Bool :=
  match b.source with
  | .importMember "typing" y => y == b.name
  | .importModule "typing" => b.name == "typing"
  | _ => false

/-- The rejections of the rebinding rule in one scope, whose bindings are `bs`. `dependencies`
are the names that the class statements in this scope rely on, and `shadows n` says whether a
binding of the builtin `n` in this scope shadows the builtin for some code. A name of
`alternatives` may be bound twice: it stands for one of two classes (SHAPE-7). -/
def checkRebindingIn (m : String) (bs : Array Binding) (dependencies : Std.HashSet String)
    (shadows : String → Bool := fun _ => true) (alternatives : Std.HashSet String := {}) :
    Array Rejection := Id.run do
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
    if k ≥ 1 && (fixed.contains b.name || dependencies.contains b.name) &&
        !alternatives.contains b.name then
      out := out.push (rej b.range s!"{b.name} bound again")
    else if !isDunder b.name && allBuiltinsSet.contains b.name && shadows b.name then
      -- REFL-3: no binding of a builtin's name.
      out := out.push (rej b.range s!"the builtin {b.name} bound")
    else if pyLateSpelledNames.contains b.name && !bindsSpelledName b then
      let message := s!"{b.name}, which PyLate v0 reads by its spelling in an annotation, bound to something else"
      out := out.push { rule := .typingNameBinding, module := m, range := b.range, message }
  return out

/-- The names that a class body reads outside the bodies of the functions in it: in its
statements, its methods' decorators, defaults and annotations, and its nested classes. The
property accessors' reads (`propertyAccessorReads`) don't count. -/
def classBodyReads (body : Array (stmt SourceRange)) : Std.HashSet String :=
  let accessors := propertyAccessorReads body
  let ns := nodes body
  let fnBodies := outermost <| ns.filterMap fun
    | .stmt (.FunctionDef _ _ _ fb ..) | .stmt (.AsyncFunctionDef _ _ _ fb ..) => blockRange? fb.val
    | _ => none
  ns.foldl (fun s n => match n with
    | .expr (.Name r x ctx) =>
      if isWrite ctx || withinAny fnBodies r || accessors.contains r.start.byteIdx then s
      else s.insert x.val
    | _ => s) {}

/-- The rejections of the rebinding rule over a module: its own scope, with the stores that
functions declare `global`, and every function and class body in it. -/
def checkRebinding (mi : ModuleInfo) : Array Rejection :=
  let m := mi.name
  let ns := mi.nodes
  let table := mi.scopes
  -- Stores in a function or class body of names it declares `global` bind in the module.
  let moduleBindings := scopeBindings mi.stmts ++ globalStoreBindings ns table
  -- A name that each branch of one top-level `if` binds once (`ifElseValues?`), and that the
  -- class statements use only in their bases, stands for one of two classes (SHAPE-7).
  let nonBase := (scopeClasses mi.stmts).foldl (fun s c => match c with
    | .ClassDef _ _ _ _ cbody decos _ => (classDependencies #[] decos.val cbody.val).foldl (·.insert ·) s
    | _ => s) ({} : Std.HashSet String)
  let alternatives : Std.HashSet String := (bindingMap moduleBindings).fold (fun s x bs => match bs with
    | #[b₁, b₂] => if (ifElseValues? mi.ifBranches b₁ b₂).isSome && !nonBase.contains x then s.insert x else s
    | _ => s) {}
  let moduleScope := checkRebindingIn m moduleBindings (scopeDependencies mi.stmts)
    (alternatives := alternatives)
  let inner := ns.flatMap fun
    | .stmt (.FunctionDef _ _ args body ..) | .stmt (.AsyncFunctionDef _ _ args body ..) =>
      let s := table.names body.val
      let bs := (paramBindings args ++ s.bindings).filter (!s.outside.contains ·.name)
      checkRebindingIn m bs (classesDependencies s.classes)
    | .stmt (.ClassDef _ _ _ _ body ..) =>
      let s := table.names body.val
      let bs := s.bindings.filter (!s.outside.contains ·.name)
      -- An exception to REFL-3: a class body's names are the class's attributes, and a method's
      -- body doesn't see them. So a builtin's name bound in a class body is rejected only if the
      -- class body reads it outside its methods' bodies: in a decorator, a default, an
      -- annotation, a class-level statement, or a nested class.
      checkRebindingIn m bs (classesDependencies s.classes) (classBodyReads body.val).contains
    -- A `lambda`'s parameters, and a comprehension's targets, bind in scopes of their own.
    | .expr (.Lambda _ args _) => checkRebindingIn m (paramBindings args) {}
    | .expr (.ListComp _ _ gens) | .expr (.SetComp _ _ gens) | .expr (.DictComp _ _ _ gens)
    | .expr (.GeneratorExp _ _ gens) =>
      let targets := gens.val.flatMap fun
        | .mk_comprehension _ t _ _ _ => (walkExpr #[] t).filterMap fun
          | .expr (.Name r x (.Store _)) => some ({ name := x.val, range := r } : Binding)
          | _ => none
      checkRebindingIn m targets {}
    | _ => #[]
  -- A class statement in a loop's body binds a new class to its name on each pass.
  let loopBodies := ns.filterMap fun
    | .stmt (.For _ _ _ body ..) | .stmt (.AsyncFor _ _ _ body ..) | .stmt (.While _ _ body _) =>
      blockRange? body.val
    | _ => none
  let scopes := ns.filterMap innerScope?
  let inLoop := ns.filterMap fun
    | .stmt (.ClassDef r n ..) =>
      -- In a loop of its own scope: no function or class body lies between the two.
      if loopBodies.any (fun l => within r l && !scopes.any (fun sc => within r sc && within sc l))
      then some ({ rule := .rebinding, module := m, range := r,
                   message := s!"class {n.val} defined in a loop, which binds it on each pass" } :
                  Rejection)
      else none
    | _ => none
  moduleScope ++ inner ++ inLoop

end

end StrataPython.Admission
