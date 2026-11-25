/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Names
public import StrataPython.Admission.Classes

/-! # The admission pass's rule for typing members used as values

A typing member such as `List` is a type. PyHard admits it where Python uses it as a type: in an
annotation, as a class base that the pass models (`TypedDict` and the typing collections), and in
a module-level alias such as `Vec = List[float]`. Used as a value, as in `isinstance(x, List)`, it
runs typing's own code, which isn't modelled yet. So does a typing member that a type expression
hands to user code: `k[List]` calls `k.__getitem__(List)`.

The rule follows names through the program's scopes: imports, also in a function, imports from
program modules, and aliases. It errs towards rejecting: a name counts as a typing member if any
of its bindings may make it one.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange)
open StrataPython (stmt expr)

public section

/-! ## Scopes -/

/-- A function, class, `lambda` or comprehension scope, as the typing rule sees it. -/
structure TypingScope where
  /-- Its body's range. -/
  range : SourceRange
  /-- A part of `range` that the enclosing scope evaluates: a comprehension's first iterable. -/
  outside : Option SourceRange := none
  isClass : Bool
  /-- The names it binds. -/
  names : Std.HashSet String
  /-- What its bindings bind each of its names to: its own bindings, the stores that nested
  function and class bodies make in it through `nonlocal`, and `.other` for a parameter. -/
  sources : Std.HashMap String (Array BindingSource)

/-- For each function's and class's body among the nodes `ns` of a module, by the body's range as
`(start, stop)`, the bindings that the function and class bodies nested in it, at any depth, make
through `nonlocal`, with each body's names read from `table`, the module's `scopeTable`. One pass
with a stack of the open bodies gives each such binding to every body that encloses its own. -/
def nonlocalStores (ns : Array Node) (table : ScopeTable) :
    Std.HashMap (Nat × Nat) (Array Binding) := Id.run do
  let mut stack : Array SourceRange := #[]
  let mut out : Std.HashMap (Nat × Nat) (Array Binding) := {}
  for n in ns do
    let r := match n with
      | .stmt s => s.ann
      | .expr e => e.ann
    -- Each pop removes one body, so the loop runs at most once per body, and once more per node.
    for _ in [0:stack.size] do
      if stack.back?.any fun b => b.stop.byteIdx ≤ r.start.byteIdx then
        stack := stack.pop
      else break
    let body? := match n with
      | .stmt (.FunctionDef _ _ _ body ..) | .stmt (.AsyncFunctionDef _ _ _ body ..)
      | .stmt (.ClassDef _ _ _ _ body ..) => some body.val
      | _ => none
    if let some body := body? then
      if let some range := blockRange? body then
        let s := table.names body
        if !s.nonlocals.isEmpty then
          let stores := s.bindings.filter (s.nonlocals.contains ·.name)
          for b in stack do
            out := out.alter (b.start.byteIdx, b.stop.byteIdx) (some <| ·.getD #[] ++ stores)
        stack := stack.push range
  return out

/-- The scope that a node opens, as the typing rule sees it, with a function's or class's names
read from `table`, the `scopeTable` of the node's module, and the stores that nested bodies make
in it through `nonlocal` from `stores` (`nonlocalStores`). -/
def typingScope? (table : ScopeTable) (stores : Std.HashMap (Nat × Nat) (Array Binding))
    (n : Node) : Option TypingScope :=
  (localScopeIn table n).map fun s =>
    let (isClass, body, params) := match n with
      | .stmt (.ClassDef _ _ _ _ body ..) => (true, body.val, #[])
      | .stmt (.FunctionDef _ _ args body ..) | .stmt (.AsyncFunctionDef _ _ args body ..) =>
        (false, body.val, paramNames args)
      | .expr (.Lambda _ args _) => (false, #[], paramNames args)
      -- A comprehension's targets hold its iterables' items.
      | .expr (.ListComp ..) | .expr (.SetComp ..) | .expr (.DictComp ..) | .expr (.GeneratorExp ..) =>
        (false, #[], s.names.toArray)
      | _ => (false, #[], #[])
    let add (m : Std.HashMap String (Array BindingSource)) (n : String) (src : BindingSource) :=
      if s.names.contains n then m.alter n (·.getD #[] |>.push src) else m
    let nested := ((blockRange? body).bind fun r =>
      stores.get? (r.start.byteIdx, r.stop.byteIdx)).getD #[]
    let bound := ((table.names body).bindings ++ nested).foldl
      (fun m b => add m b.name b.source) {}
    let sources := params.foldl (fun m p => add m p .other) bound
    { range := s.range, outside := s.outside, isClass, names := s.names, sources }

/-- For each node of `ns`, in order, the scopes open when the walk reaches it, outermost first,
by one pass with a stack. Only those whose range contains the node's enclose it: a function's
parameters come after the function in `ns`, but lie outside its body. `table` is the module's
`scopeTable`. -/
def typingStacks (ns : Array Node) (table : ScopeTable := scopeTable ns) :
    Array (Array TypingScope) := Id.run do
  let stores := nonlocalStores ns table
  let mut stack : Array TypingScope := #[]
  let mut out := #[]
  for n in ns do
    let r := match n with
      | .stmt s => s.ann
      | .expr e => e.ann
    -- Each pop removes one scope, so the loop runs at most once per scope, and once more per node.
    for _ in [0:stack.size] do
      if stack.back?.any fun s => s.range.stop.byteIdx ≤ r.start.byteIdx then
        stack := stack.pop
      else break
    out := out.push stack
    if let some s := typingScope? table stores n then stack := stack.push s
  return out

/-- Where a name read at `r` may be bound, given the scopes `stack` around it: what the bindings
in the enclosing scopes that it may read bind it to, and whether the read may reach the module's
scope. The innermost function or `lambda` scope that binds the name decides. A class body reads
its own names, and reads the outer binding of a name before its own binding is made, so a class
that is the innermost scope adds its bindings and doesn't decide. Code nested in a class doesn't
see the class's names. -/
def lookupLocal (stack : Array TypingScope) (r : SourceRange) (n : String) :
    Array BindingSource × Bool :=
  go stack.size true #[]
where
  /-- The scopes below index `i`, innermost first, with the bindings `acc` found so far.
  `innermost` says whether no enclosing scope has been passed yet. -/
  go : Nat → Bool → Array BindingSource → Array BindingSource × Bool
    | 0, _, acc => (acc, true)
    | i + 1, innermost, acc => match stack[i]? with
      | some s =>
        if !within r s.range || s.outside.any (within r ·) then go i innermost acc
        else if s.isClass then
          go i false (if innermost then acc ++ s.sources.getD n #[] else acc)
        else if s.names.contains n then (acc ++ s.sources.getD n #[], false)
        else go i false acc
      | none => (acc, true)

/-! ## Names -/

/-- What the typing rule knows about the program. -/
structure TypingEnv where
  program : ProgramInfo
  /-- Each module's bindings, by name: its own, and those that function and class bodies make
  in it through `global`. -/
  bindings : Std.HashMap String (Std.HashMap String (Array Binding))
  /-- The typing member that each module-level name may denote, as `(module, name) ↦ member`. -/
  named : Std.HashMap (String × String) String := {}
  /-- The module-level names, as `(module, name)`, that are bound once, to a value whose own code
  is CPython's or typing's: a typing member, or an alias whose value is `safeType`. -/
  safe : Std.HashSet (String × String) := {}
  /-- The fuel of a resolution through `resolveExpr`: the program's node count. -/
  fuel : Nat := 0

/-- The bindings of `n` in module `m`. -/
def TypingEnv.moduleBindings (env : TypingEnv) (m n : String) : Array Binding :=
  ((env.bindings.get? m).bind (·.get? n)).getD #[]

/-- The typing member that an import binds a name to, if it may be one. -/
def TypingEnv.sourceMember (env : TypingEnv) : BindingSource → Option String
  | .importMember "typing" x => some x
  | .importMember pm x => env.named.get? (pm, x)
  | _ => none

/-- The module that an import binds a name to: `typing` and modules outside the program, or a
program module. -/
def TypingEnv.sourceModule (env : TypingEnv) : BindingSource → Option String
  | .importModule path => some path
  | .importMember pm y =>
    if env.program.modules.contains s!"{pm}.{y}" && env.program.imports.fromRead pm y == .submodule
    then some s!"{pm}.{y}" else none
  | _ => none

/-- Whether `q.a`, read at position `pos` of module `m`, reads the program's submodule `q.a`
(`ImportFacts.read`). -/
def TypingEnv.readsSubmodule (env : TypingEnv) (m : String) (pos : Nat) (q a : String) : Bool :=
  env.program.modules.contains s!"{q}.{a}" &&
    env.program.imports.read m pos q a ==
      .submodule

/-- The modules that `e`, read in module `m` within the scopes `stack`, may denote. -/
def TypingEnv.modulesOf (env : TypingEnv) (m : String) (stack : Array TypingScope) :
    expr SourceRange → Array String
  | .Name r x _ =>
    let (srcs, toModule) := lookupLocal stack r x.val
    let atModule := if toModule then (env.moduleBindings m x.val).map (·.source) else #[]
    (srcs ++ atModule).filterMap env.sourceModule
  | .Attribute r v a _ => (env.modulesOf m stack v).filterMap fun q =>
    if env.readsSubmodule m r.start.byteIdx q a.val then some s!"{q}.{a.val}" else none
  | _ => #[]

/-- The typing member that a name or an attribute `e`, read in module `m` within the scopes
`stack`, may denote. -/
def TypingEnv.memberOf (env : TypingEnv) (m : String) (stack : Array TypingScope) :
    expr SourceRange → Option String
  | .Name r n _ =>
    let (srcs, toModule) := lookupLocal stack r n.val
    (srcs.findSome? env.sourceMember).orElse fun _ =>
      if toModule then env.named.get? (m, n.val) else none
  | .Attribute _ v a _ => (env.modulesOf m stack v).findSome? fun q =>
    if q == "typing" then some a.val else env.named.get? (q, a.val)
  | _ => none

/-- Whether every binding in `bs`, of module `m`, is a class statement whose decorators return
the class (`keepsClass`), and there is one. -/
def TypingEnv.allClasses (env : TypingEnv) (m : String) (bs : Array Binding) : Bool :=
  !bs.isEmpty && bs.all fun b => match b.source with
    | .cls => b.decorators.all (keepsClass env.program env.fuel m {})
    | _ => false

/-- Whether an import binds a name to a typing member that is bound once wherever it comes from:
a member of `typing`, or a `safe` name of a program module. -/
def TypingEnv.sourceSafe (env : TypingEnv) : BindingSource → Bool
  | .importMember "typing" _ => true
  | .importMember pm x => env.safe.contains (pm, x)
  | _ => false

/-- Whether the module-level name `n` of module `m` denotes a type whose own code is CPython's or
typing's: a `safe` name, a class of the program, or a builtin that the module doesn't bind. -/
def TypingEnv.moduleSafe (env : TypingEnv) (m n : String) : Bool :=
  let bs := env.moduleBindings m n
  env.safe.contains (m, n) || env.allClasses m bs || (bs.isEmpty && allBuiltinsSet.contains n)

/-- Whether every binding that `e`, read in module `m` within the scopes `stack`, may denote is a
module, and there is one. -/
def TypingEnv.modulesOnly (env : TypingEnv) (m : String) (stack : Array TypingScope) :
    expr SourceRange → Bool
  | .Name r x _ =>
    let (srcs, toModule) := lookupLocal stack r x.val
    let all := srcs ++ (if toModule then (env.moduleBindings m x.val).map (·.source) else #[])
    !all.isEmpty && all.all fun s => (env.sourceModule s).isSome
  | .Attribute r v a _ =>
    env.modulesOnly m stack v && (env.modulesOf m stack v).all fun q =>
      env.readsSubmodule m r.start.byteIdx q a.val
  | _ => false

/-- Whether a name or an attribute, read in module `m` within the scopes `stack`, denotes a type
whose own code is CPython's or typing's, whichever of its bindings it reads: a typing member, a
builtin, or a module-level class of the program (`allClasses`). -/
def TypingEnv.safeName (env : TypingEnv) (m : String) (stack : Array TypingScope)
    (e : expr SourceRange) : Bool :=
  match e with
  | .Name r n _ =>
    let (srcs, toModule) := lookupLocal stack r n.val
    (!srcs.isEmpty || toModule) && srcs.all env.sourceSafe && (!toModule || env.moduleSafe m n.val)
  | .Attribute _ v a _ =>
    let qs := env.modulesOf m stack v
    -- `q.a` reads `q`'s value only if there is no submodule `q.a`.
    env.modulesOnly m stack v && !qs.isEmpty && qs.all fun q =>
      q == "typing" || env.program.modules.contains q && env.moduleSafe q a.val &&
        !env.program.modules.contains s!"{q}.{a.val}"
  | _ => false

/-- Whether evaluating the type expression `e`, in module `m` within the scopes `stack`, runs only
CPython's or typing's code: its names are `safeName`s, combined by subscripts, `|`, tuples and
lists, with constants. -/
def TypingEnv.safeType (env : TypingEnv) (m : String) (stack : Array TypingScope) :
    expr SourceRange → Bool
  | e@(.Name ..) | e@(.Attribute ..) => env.safeName m stack e
  | .Subscript _ v i _ => env.safeType m stack v && env.safeType m stack i
  | .BinOp _ l (.BitOr _) r => env.safeType m stack l && env.safeType m stack r
  | .Tuple _ es _ | .List _ es _ => es.val.attach.all fun ⟨e, _⟩ => env.safeType m stack e
  | .Constant .. => true
  | .UnaryOp _ (.USub _) (.Constant ..) => true
  | _ => false
termination_by e => sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals (try have := ann_mem_sizeOf ‹_ ∈ _›)
  all_goals omega

/-- The parts of the type expression `e` whose values code other than CPython's or typing's
receives: the slice of a subscript whose head isn't `safeType`, and both operands of an operator
with an operand that isn't. -/
def TypingEnv.valueParts (env : TypingEnv) (m : String) (stack : Array TypingScope)
    (e : expr SourceRange) : Array (expr SourceRange) :=
  if env.safeType m stack e then #[] else
  match e with
  | .Subscript _ v i _ =>
    env.valueParts m stack v ++ (if env.safeType m stack v then env.valueParts m stack i else #[i])
  | .BinOp _ l _ r => #[l, r]
  | .Attribute _ v _ _ => env.valueParts m stack v
  | .Tuple _ es _ | .List _ es _ => es.val.attach.flatMap fun ⟨e, _⟩ => env.valueParts m stack e
  | _ => #[]
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals (try have := ann_mem_sizeOf ‹_ ∈ _›)
  all_goals omega

/-! ## Aliases -/

/-- The candidates for a module-level type alias of module `mi`: a name bound once, by a
statement of the module's top level, `X = T` or `X: A = T`. Each is given with its value. -/
def TypingEnv.aliasCandidates (env : TypingEnv) (mi : ModuleInfo) :
    Array (String × expr SourceRange) :=
  mi.stmts.filterMap fun
    | .Assign _ targets v _ => match targets.val with
      | #[.Name _ t _] => once t.val v
      | _ => none
    | .AnnAssign _ (.Name _ t _) _ v _ => v.val.bind (once t.val)
    | _ => none
where
  once (t : String) (v : expr SourceRange) : Option (String × expr SourceRange) :=
    if (env.moduleBindings mi.name t).size == 1 then some (t, v) else none

/-- Whether the name `x` at `r`, read in module `m` within the scopes `stack`, is a builtin
generic (`builtinGenerics`) that nothing binds. -/
def TypingEnv.builtinGenericAt (env : TypingEnv) (m : String) (stack : Array TypingScope)
    (r : SourceRange) (x : String) : Bool :=
  let (srcs, toModule) := lookupLocal stack r x
  builtinGenerics.contains x && srcs.isEmpty && toModule && (env.moduleBindings m x).isEmpty

/-- The module-level type aliases of module `mi`, whose values `checkTypingValues` exempts: the
candidates (`aliasCandidates`) whose value runs only CPython's or typing's code (`safeType`) and
names a typing member or subscripts a builtin generic, e.g. `B = List[int]` or `D = dict[str, int]`.
CPython 3.12 evaluates such a value at once, so `check` gives it the rules of an evaluated
annotation. -/
def TypingEnv.typeAliases (env : TypingEnv) (mi : ModuleInfo) : Array (String × expr SourceRange) :=
  (env.aliasCandidates mi).filter fun (_, v) => env.safeType mi.name #[] v &&
    (walkExpr #[] v).any fun
      | .expr e@(.Name ..) | .expr e@(.Attribute ..) => (env.memberOf mi.name #[] e).isSome
      | .expr (.Subscript _ (.Name nr x _) _ _) => env.builtinGenericAt mi.name #[] nr x.val
      | _ => false

/-- What the typing rule knows about program `p`. `named` holds names imported from `typing`,
names imported from a program module where they denote a typing member, and the alias candidates
whose value is `safeType` and mentions a typing member, e.g. `Vec = List[float]` or
`D = dict[str, Vec]`. Any other binding needs no entry: a typing member in its value is itself a
use as a value. `safe` holds the names bound once by such an import or such an alias, mentioning
a typing member or not. Both are computed as one fixpoint, which each round grows by an entry or
ends. -/
def typingEnv (p : ProgramInfo) : TypingEnv := Id.run do
  let bindings := p.modules.fold (fun acc name mi =>
    acc.insert name (bindingMap (scopeBindings mi.stmts ++ globalStoreBindings mi.nodes mi.scopes))) {}
  let env0 : TypingEnv :=
    { program := p, bindings, fuel := p.modules.fold (fun n _ mi => n + mi.nodes.size) 2 }
  let sources : Array (String × String × (BindingSource ⊕ expr SourceRange)) :=
    p.modules.toArray.flatMap fun (m, mi) =>
      let imports := ((bindings.getD m {}).toArray.flatMap fun (name, bs) => bs.filterMap fun b =>
        if b.fromImport then some (m, name, .inl b.source) else none)
      imports ++ (env0.aliasCandidates mi).map fun (name, v) => (m, name, .inr v)
  let mut env := env0
  for _ in [0:2 * sources.size + 1] do
    let mut grew := false
    for (m, name, src) in sources do
      let once := (env.moduleBindings m name).size == 1
      if once && !env.safe.contains (m, name) then
        let isSafe := match src with
          | .inl s => env.sourceSafe s
          | .inr v => env.safeType m #[] v
        if isSafe then
          env := { env with safe := env.safe.insert (m, name) }
          grew := true
      if env.named.contains (m, name) then continue
      let found := match src with
        | .inl s => env.sourceMember s
        | .inr v =>
          if env.safeType m #[] v then
            -- One walk for both searches: with the walk inside a search, the compiled code
            -- walks `v` again at each of its nodes.
            let parts := walkExpr #[] v
            parts.findSome? (fun
              | .expr e@(.Name ..) | .expr e@(.Attribute ..) => env.memberOf m #[] e
              | _ => none)
            -- `V = list[int]` makes `V` a generic alias too.
            |>.orElse fun _ => parts.findSome? fun
              | .expr (.Subscript _ (.Name r x _) _ _) =>
                if env.builtinGenericAt m #[] r x.val then some s!"builtins.{x.val}" else none
              | _ => none
          else none
      if let some t := found then
        env := { env with named := env.named.insert (m, name) t }
        grew := true
    if !grew then break
  return env

/-! ## The rule -/

/-- The rejections of typing members that module `mi` uses as values. Annotations and the
modelled class bases are exempt, except the parts that they hand to user code
(`TypingEnv.valueParts`); a module-level alias is exempt when its value is `safeType`. -/
def checkTypingValues (env : TypingEnv) (mi : ModuleInfo) : Array Rejection := Id.run do
  let m := mi.name
  let stacks := typingStacks mi.nodes mi.scopes
  let stackAt (i : Nat) : Array TypingScope := stacks[i]?.getD #[]
  let rec head : expr SourceRange → expr SourceRange
    | .Subscript _ v _ _ => head v
    | e => e
  let modelledBase (i : Nat) (b : expr SourceRange) : Bool :=
    match env.memberOf m (stackAt i) (head b) with
    | some n => (n == "TypedDict" || typingCollections.contains n) && isTypeAnnotation false false b
    | none => false
  let partly : Array (expr SourceRange × Array TypingScope) := mi.nodes.zipIdx.flatMap fun (n, i) =>
    let bases := match n with
      | .stmt (.ClassDef _ _ bases ..) => bases.val.filter (modelledBase i)
      | _ => #[]
    (annotations n ++ bases).map (·, stackAt i)
  let aliases := (env.typeAliases mi).map (·.2.ann)
  -- A `type` statement's value is evaluated lazily, as a type.
  let typeStatements := mi.nodes.filterMap fun
    | .stmt (.TypeAlias _ _ _ v) => some v.ann
    | _ => none
  let exempt := outermost (partly.map (·.1.ann) ++ aliases ++ typeStatements)
  let baseRanges := mi.nodes.flatMap fun
    | .stmt (.ClassDef _ _ bases ..) => bases.val.map (·.ann)
    | _ => #[]
  let handed := outermost (partly.flatMap fun (e, stack) => (env.valueParts m stack e).map (·.ann))
  -- The name rules reject the uses of `TypedDict` themselves (`checkNameNode`), so this rule
  -- leaves out the reads that denote it for certain: a name that the read's scope binds only by
  -- `from typing import TypedDict`, and `t.TypedDict` for a name `t` that it binds only by
  -- `import typing` (`nameReads`).
  let reads := nameReads mi.stmts mi.nodes (fun _ _ => none) mi.scopes
  let mut out : Array Rejection := #[]
  for (n, i) in mi.nodes.zipIdx do
    let .expr e := n | continue
    -- A generic alias of a builtin, e.g. `dict[str, int]`, as a value. A class base is no value:
    -- `class K(list[int])` derives from `list`.
    if let .Subscript r (.Name nr x _) _ ctx := e then
      if !isWrite ctx && env.builtinGenericAt m (stackAt i) nr x.val &&
          !(withinAny exempt r && !withinAny handed r) && !withinAny baseRanges r then
        out := out.push { rule := .unmodelledMember, module := m, range := r,
                          message := s!"{x.val}[…] used as a value" }
      continue
    match e with
    | .Name xr _ ctx =>
      if isWrite ctx || reads.members.mustImport? xr == some ("typing", "TypedDict") then continue
    | .Attribute _ v a ctx =>
      let viaTyping := match v with
        | .Name tr _ _ => reads.modules.get? tr.start.byteIdx == some "typing"
        | _ => false
      if isWrite ctx || a.val == "TypedDict" && viaTyping then continue
    | _ => continue
    if withinAny exempt e.ann && !withinAny handed e.ann then continue
    if let some t := env.memberOf m (stackAt i) e then
      let what := if t.startsWith "builtins." then s!"{(t.drop 9).toString}[…]" else s!"typing.{t}"
      out := out.push { rule := .unmodelledMember, module := m, range := e.ann,
                        message := s!"{what} used as a value" }
  return out

end

end StrataPython.Admission
