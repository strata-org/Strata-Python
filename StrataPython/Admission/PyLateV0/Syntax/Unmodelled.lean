/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Whole-module checks that refuse what the analysis would get wrong.

The analysis puts every `def` and `class` in scope from the start and keeps the first one, gives a
function body only its parameters, knows a fixed set of builtins, and doesn't evaluate
annotations. On a program that relies on CPython doing otherwise, its results would be wrong, so
these checks refuse such a program instead:
- module-level code that may read a later `def` or `class`, directly or through a call;
- a `def` or `class` whose name is bound again at module level, or deleted;
- `dataclass` or `TypedDict` used before its import;
- an annotation that names something not bound yet;
- an unmodelled builtin or module dunder;
- a function that reads a module variable.
-/
module

public import StrataPython.Admission.PyLateV0.Syntax.Nodes
public import StrataPython.AstWalk
public import StrataPython.Builtins

@[expose] public section

namespace StrataPython.Admission.PyLateV0

open StrataPython (stmt expr)
open StrataPython.AstWalk (Node walkStmts walkStmt walkExpr)

/-- A finding of these checks: where, the rule, and the detail. `Check.lean` turns it into a
violation. -/
abbrev Finding := Pos × String × String

/-- A finding at `p`. -/
def violAt (p : Pos) (rule detail : String) : Finding := (p, rule, detail)

/-- The name a module-level statement binds as a `def` or `class`. -/
def defName? : stmt Pos → Option String
  | .FunctionDef _ n .. | .AsyncFunctionDef _ n .. | .ClassDef _ n .. => some n.val
  | _ => none

/-- The names that loads in `ns` read. -/
def loadedNames (ns : Array (Node Pos)) : Array (String × Pos) :=
  ns.filterMap fun
    | .expr (.Name p n (.Load _)) => some (n.val, p)
    | _ => none

/-- The names that stores in `ns` write. -/
def storedNames (ns : Array (Node Pos)) : Array String :=
  ns.filterMap fun
    | .expr (.Name _ n (.Store _)) | .expr (.Name _ n (.Del _)) => some n.val
    | _ => none

/-- The annotations of a function or an annotated assignment. -/
def annotationsOf : stmt Pos → Array (expr Pos)
  | .FunctionDef _ _ args _ _ ret .. | .AsyncFunctionDef _ _ args _ _ ret .. =>
    let argAnns := match args with
      | .mk_arguments _ posonly ps vararg kwonly _ kwarg _ =>
        (posonly.val ++ ps.val ++ vararg.val.toArray ++ kwonly.val ++ kwarg.val.toArray).filterMap
          fun | .mk_arg _ _ ann _ => ann.val
    argAnns ++ ret.val.toArray
  | .AnnAssign _ _ a _ _ => #[a]
  | _ => #[]

/-- The nodes of a `def` that run when the `def` runs: its decorators, defaults and annotations. -/
def defHeader (s : stmt Pos) : Array (Node Pos) :=
  match s with
  | .FunctionDef _ _ args _ decos .. | .AsyncFunctionDef _ _ args _ decos .. =>
    match args with
    | .mk_arguments _ _ _ _ _ kwDefaults _ ds =>
      StrataPython.AstWalk.walkOptExprs ((decos.val ++ ds.val ++ annotationsOf s).foldl walkExpr #[])
        kwDefaults
  | _ => #[]

/-- The nodes of a statement that run when the statement runs at module level: for a `def`, its
header; for a `class`, its decorators, bases and keywords, the headers of its methods, and its
other statements; otherwise the whole statement. -/
def runsNow (s : stmt Pos) : Array (Node Pos) :=
  match s with
  | .FunctionDef .. | .AsyncFunctionDef .. => defHeader s
  | .ClassDef _ _ bases kws body decos _ =>
    let kwExprs := kws.val.map fun | .mk_keyword _ _ v => v
    let header := (decos.val ++ bases.val ++ kwExprs).foldl walkExpr #[]
    body.val.foldl (fun acc st => match st with
      | .FunctionDef .. | .AsyncFunctionDef .. => acc ++ defHeader st
      | st => walkStmt acc st) header
  | s => walkStmt #[] s

/-- The names a function's or lambda's parameters bind. -/
def paramNames : StrataPython.arguments Pos → List String
  | .mk_arguments _ posonly ps vararg kwonly _ kwarg _ =>
    (posonly.val ++ ps.val ++ vararg.val.toArray ++ kwonly.val ++ kwarg.val.toArray).toList.map
      fun | .mk_arg _ a _ _ => a.val

/-- The positions of the names in `ns` that a lambda or comprehension in `ns` binds itself: its
parameters or targets, and the loads of them inside it. The first iterable of a comprehension
runs in the enclosing scope, so its loads are left out. -/
def nestedLocals (ns : Array (Node Pos)) : List Pos :=
  ns.toList.flatMap fun
    | .expr (.Lambda _ args body) =>
      let ps := paramNames args
      ((loadedNames (walkExpr #[] body)).filter (ps.contains ·.1)).toList.map (·.2)
    | .expr (.ListComp _ elt gens) | .expr (.SetComp _ elt gens)
    | .expr (.GeneratorExp _ elt gens) => comp #[elt] gens.val
    | .expr (.DictComp _ k v gens) => comp #[k, v] gens.val
    | _ => []
where
  comp (elts : Array (expr Pos)) (gens : Array (StrataPython.comprehension Pos)) : List Pos :=
    let targets := gens.map fun | .mk_comprehension _ t _ _ _ => t
    let inner := gens.zipIdx.foldl (fun acc (g, i) => match g with
      | .mk_comprehension _ t it ifs _ =>
        let acc := walkExpr acc t
        let acc := if i == 0 then acc else walkExpr acc it
        ifs.val.foldl walkExpr acc) (elts.foldl walkExpr #[])
    let bound := storedNames (targets.foldl walkExpr #[])
    inner.toList.filterMap fun
      | .expr (.Name p x _) => if bound.contains x.val then some p else none
      | _ => none

/-- The names an import statement binds. -/
def importedNames : stmt Pos → Array String
  | .Import _ as | .ImportFrom _ _ as _ =>
    as.val.map fun | .mk_alias _ n a => (a.val.map (·.val)).getD n.val
  | _ => #[]

/-- The position of a `def` or `class` statement. -/
def defPos? : stmt Pos → Option Pos
  | .FunctionDef p .. | .AsyncFunctionDef p .. | .ClassDef p .. => some p
  | _ => none

/-- The names that a module-level statement surely binds when it completes: a `def` or `class`
name, an imported name, and a name target of an assignment. -/
def surelyBound : stmt Pos → Array String
  | .Assign _ ts _ _ => ts.val.filterMap fun
    | .Name _ x _ => some x.val
    | _ => none
  | .AnnAssign _ (.Name _ x _) _ v _ => if v.val.isSome then #[x.val] else #[]
  | s => (defName? s).toArray ++ importedNames s

/-- The annotations a module-level statement evaluates when it runs: its own, a `def`'s, and those
of every statement nested in it whose code runs with it, e.g. in an `if`, a `try` or a class body,
but not in a function body. -/
def runsAnnotations (s : stmt Pos) : Array (expr Pos) :=
  match s with
  | .FunctionDef .. | .AsyncFunctionDef .. => annotationsOf s
  | _ =>
    let all := walkStmt #[] s
    -- The statements of function bodies run when the function is called.
    let inBodies : Std.HashSet NodeId := all.foldl (fun acc n => match n with
      | .stmt (.FunctionDef _ _ _ body ..) | .stmt (.AsyncFunctionDef _ _ _ body ..) =>
        (walkStmts #[] body).foldl (fun acc n => match n with
          | .stmt t => acc.insert t.ann.id
          | _ => acc) acc
      | _ => acc) {}
    all.flatMap fun
      | .stmt t => if inBodies.contains t.ann.id then #[] else annotationsOf t
      | _ => #[]

/-- The largest index of a module-level `def` or `class` that code reading `start` may reach:
`start` itself, and through each `def` and `class` it reads (`succ`), transitively. `none` if it
reaches none. Each round adds at least one name or ends, so `firstIdx.size + 2` rounds are
enough; if they weren't, the answer is every `def`. -/
def reachFrom (firstIdx : Std.HashMap String Nat) (succ : String → Array String)
    (start : Array String) : Option Nat := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut frontier := start
  let mut best : Option Nat := none
  for _ in [0:firstIdx.size + 2] do
    if frontier.isEmpty then return best
    let mut next : Array String := #[]
    for x in frontier do
      if seen.contains x then continue
      seen := seen.insert x
      if let some i := firstIdx.get? x then best := some (max i (best.getD 0))
      next := next ++ (succ x).filter (!seen.contains ·)
    frontier := next
  if frontier.isEmpty then return best
  return firstIdx.fold (fun b _ i => some (max i (b.getD 0))) best

/-- The names a `def` or `class` binds in its own bodies: parameters, imported names and stored
names. -/
def localNamesOf (s : stmt Pos) : Std.HashSet String :=
  let ns := walkStmt #[] s
  let params := ns.toList.flatMap fun
    | .stmt (.FunctionDef _ _ args ..) | .stmt (.AsyncFunctionDef _ _ args ..) => paramNames args
    | _ => []
  let imported := ns.toList.flatMap fun
    | .stmt s => (importedNames s).toList
    | _ => []
  (params ++ imported ++ (storedNames ns).toList).foldl (·.insert ·) {}

/-- The whole-module violations of `body`. `known` lists the builtins the analysis models. -/
def unmodelledViolations (known : List String) (body : Array (stmt Pos)) : Array Finding :=
  Id.run do
  let mut out : Array Finding := #[]
  let all := StrataPython.AstWalk.nodes body
  let knownSet : Std.HashSet String := known.foldl (·.insert ·) {}
  let defs : Std.HashSet String := (body.filterMap defName?).foldl (·.insert ·) {}
  -- Every binding of the module, anywhere: a load of one of these is not a builtin.
  let boundAnywhere : Std.HashSet String := ((storedNames all).toList ++ (all.toList.flatMap fun
    | .stmt s => (defName? s).toList ++ (importedNames s).toList ++ match s with
      | .FunctionDef _ _ args .. | .AsyncFunctionDef _ _ args .. => paramNames args
      | _ => []
    | _ => [])).foldl (·.insert ·) {}
  -- The module's own code, outside `def` and `class` bodies, and the names it binds.
  let moduleLevel := body.foldl (fun acc s => match s with
    | .FunctionDef .. | .AsyncFunctionDef .. | .ClassDef .. => acc
    | s => walkStmt acc s) #[]
  let moduleNested : Std.HashSet NodeId := (nestedLocals moduleLevel).foldl (·.insert ·.id) {}
  let moduleStores : Array String := moduleLevel.filterMap fun
    | .expr (.Name p x (.Store _)) => if moduleNested.contains p.id then none else some x.val
    | _ => none
  -- A `def` or `class` whose name the module binds more than once. An import inside a function
  -- counts too: the analysis would call the `def` there.
  let moduleBindings := (body.filterMap defName?) ++ moduleStores ++ all.flatMap fun
    | .stmt s => importedNames s
    | _ => #[]
  let count : Std.HashMap String Nat := moduleBindings.foldl (fun m x =>
    if defs.contains x then m.insert x (m.getD x 0 + 1) else m) {}
  let mut reported : Std.HashSet String := {}
  for s in body do
    if let (some x, some p) := (defName? s, defPos? s) then
      if count.getD x 0 > 1 && !reported.contains x then
        reported := reported.insert x
        out := out.push (violAt p "duplicate-def"
          s!"{x} bound more than once in the program: the analysis keeps its first def or class")
  for n in all do
    if let .stmt (.Delete _ ts) := n then
      for t in ts.val do
        if let .Name p x _ := t then
          if defs.contains x.val then
            out := out.push (violAt p "del-def" s!"del {x.val}: the analysis keeps the def bound")
  -- Code that runs at module level before a later `def` or `class` may read its name before it is
  -- bound: directly, or through a call that reaches it.
  let firstIdx : Std.HashMap String Nat := body.zipIdx.foldl (fun m (s, i) =>
    match defName? s with
    | some x => if m.contains x then m else m.insert x i
    | none => m) {}
  -- A modelled builtin runs no user code of its own. `dataclass` and `TypedDict` are bound by
  -- their imports, which the reader checks.
  let modelledCallee (x : String) := knownSet.contains x &&
    (x == "dataclass" || x == "TypedDict" || !boundAnywhere.contains x)
  -- A call of a name that isn't a `def`, a `class` or a modelled builtin, or a call of anything
  -- else, may run any `def` or `class` the module uses as a value. A local named like a `def`
  -- doesn't count as the `def`.
  let hasIndirectCall (ns : Array (Node Pos)) (locals : Std.HashSet String) := ns.any fun
    | .expr (.Call _ (.Name _ x _) _ _) =>
      locals.contains x.val || !(defs.contains x.val || modelledCallee x.val)
    | .expr (.Call ..) => true
    | _ => false
  let reads : Std.HashMap String (Array String) := body.foldl (fun m s =>
    match defName? s with
    | some x => m.insert x (m.getD x #[] ++
        ((loadedNames (walkStmt #[] s)).filterMap fun (y, _) => if defs.contains y then some y else none))
    | none => m) {}
  let indirect : Std.HashSet String := body.foldl (fun acc s =>
    match defName? s with
    | some x => if hasIndirectCall (walkStmt #[] s) (localNamesOf s) then acc.insert x else acc
    | none => acc) {}
  let calleeIds : Std.HashSet NodeId := all.foldl (fun acc n => match n with
    | .expr (.Call _ (.Name p _ _) _ _) => acc.insert p.id
    | _ => acc) {}
  let escaping : Std.HashSet String := (loadedNames all).foldl (fun acc (x, p) =>
    if defs.contains x && !calleeIds.contains p.id then acc.insert x else acc) {}
  -- "" stands for every escaping `def` and `class`, which an indirect call may reach.
  let succ (x : String) : Array String :=
    if x == "" then escaping.toArray
    else reads.getD x #[] ++ (if indirect.contains x then #[""] else #[])
  -- Each `def`'s reach is computed once.
  let reach : Std.HashMap String (Option Nat) :=
    ("" :: defs.toList).foldl (fun m x => m.insert x (reachFrom firstIdx succ #[x])) {}
  for (s, i) in body.zipIdx do
    let rn := runsNow s
    for n in rn do
      if let .expr (.Name p x (.Load _)) := n then
        if (firstIdx.get? x.val).any (i < ·) then
          out := out.push (violAt p "use-before-def"
            s!"{x.val} is read before its def or class: the analysis binds every def from the start")
    let callAt? := rn.findSome? fun
      | .expr (.Call p ..) => some p
      | .stmt (.Raise p ..) => some p
      | _ => none
    if let some p := callAt? then
      let start := (loadedNames rn).filterMap (fun (x, _) => if defs.contains x then some x else none)
      -- Module-level stores of a def's name are refused, so these are comprehension variables.
      let start := if hasIndirectCall rn ((storedNames rn).foldl (·.insert ·) {}) then
        start.push "" else start
      let best := start.foldl (fun b x => match (reach.getD x none), b with
        | some j, some k => some (max j k)
        | some j, none => some j
        | none, b => b) none
      if best.any (i < ·) then
        out := out.push (violAt p "use-before-def"
          "a call at module level that may reach a later def or class: the analysis binds every def from the start")
  -- `dataclass` and `TypedDict` used before their imports.
  let mut imported : Std.HashSet String := {}
  for s in body do
    for n in walkStmt #[] s do
      if let .expr (.Name p x (.Load _)) := n then
        if (x.val == "dataclass" || x.val == "TypedDict") && !imported.contains x.val then
          out := out.push (violAt p "unimported-name" s!"{x.val} used before its import")
    imported := (importedNames s).foldl (·.insert ·) imported
  -- The annotations a statement evaluates when it runs may only name what is surely bound by then.
  let mut bound : Std.HashSet String :=
    StrataPython.cpythonBuiltins.foldl (·.insert ·) knownSet
  for s in body do
    -- A `del` at module level, in any branch, may unbind a name, also before the statement's own
    -- annotations run, e.g. on a loop's next iteration.
    if defName? s |>.isNone then
      for n in walkStmt #[] s do
        if let .stmt (.Delete _ ts) := n then
          for t in ts.val do
            if let .Name _ x _ := t then bound := bound.erase x.val
    for a in runsAnnotations s do
      for (x, p) in loadedNames (walkExpr #[] a) do
        if !bound.contains x then
          out := out.push (violAt p "unbound-annotation" s!"the annotation names {x} before it is bound")
    bound := (surelyBound s).foldl (·.insert ·) bound
  -- Builtins and module dunders the analysis doesn't model. An annotation naming a builtin is
  -- left alone: CPython binds the name, and the analysis reads an annotation it doesn't know as
  -- any value.
  let inAnnotations : Std.HashSet NodeId := all.foldl (fun acc n => match n with
    | .stmt s => ((annotationsOf s).foldl walkExpr #[] |> loadedNames).foldl (·.insert ·.2.id) acc
    | _ => acc) {}
  for (x, p) in loadedNames all do
    if inAnnotations.contains p.id then continue
    let isDunder := x.length > 4 && x.startsWith "__" && x.endsWith "__"
    if !boundAnywhere.contains x && !knownSet.contains x &&
        (StrataPython.cpythonBuiltins.contains x || isDunder) then
      out := out.push (violAt p "unmodelled-builtin" s!"{x}, which the analysis doesn't model")
  -- A function body sees only its parameters, so it may not read a module variable.
  let moduleVars : Std.HashSet String :=
    moduleStores.foldl (fun acc x => if defs.contains x then acc else acc.insert x) {}
  for n in all do
    match n with
    | .stmt (.FunctionDef _ _ args fbody ..) | .stmt (.AsyncFunctionDef _ _ args fbody ..) =>
      let ns := walkStmts #[] fbody
      let nested : Std.HashSet NodeId := (nestedLocals ns).foldl (·.insert ·.id) {}
      let locals : Std.HashSet String := (paramNames args ++ (ns.filterMap fun
        | .expr (.Name p x (.Store _)) => if nested.contains p.id then none else some x.val
        | _ => none).toList).foldl (·.insert ·) {}
      for (x, p) in loadedNames ns do
        if moduleVars.contains x && !locals.contains x && !nested.contains p.id then
          out := out.push (violAt p "global-read" s!"{x}: the analysis gives a function body only its parameters")
    | _ => pure ()
  -- In a class body, CPython mangles a private name `__x` to `_C__x`, so `self.__x` in `C` and in
  -- a subclass `D` are different attributes. The analysis doesn't mangle.
  let isPrivate (x : String) := x.startsWith "__" && !x.endsWith "__"
  for n in all do
    if let .stmt (.ClassDef p _ _ _ cbody ..) := n then
      let names := (walkStmts #[] cbody).toList.flatMap fun
        | .expr (.Name _ x _) => [x.val]
        | .expr (.Attribute _ _ x _) => [x.val]
        | .stmt (.Assign _ targets value _) =>
          -- The entries of `__slots__` are mangled too.
          if targets.val.any (fun | .Name _ t _ => t.val == "__slots__" | _ => false) then
            (walkExpr #[] value).toList.filterMap fun
              | .expr (.Constant _ (.ConString _ x) _) => some x.val
              | _ => none
          else []
        | .stmt (.FunctionDef _ f args ..) | .stmt (.AsyncFunctionDef _ f args ..) =>
          f.val :: paramNames args
        | .stmt (.ClassDef _ c ..) => [c.val]
        | _ => []
      if let some x := names.find? isPrivate then
        out := out.push (violAt p "private-name"
          s!"{x} in a class body, which CPython mangles and the analysis doesn't")
  return out

end StrataPython.Admission.PyLateV0
