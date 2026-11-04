/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Names
public import StrataPython.Admission.Classes
public import StrataPython.Admission.Syntax
public import StrataPython.Admission.SyntaxProps
public import StrataPython.Dyn.Scope

/-! # The admission pass

PyHard admits a subset of Python. This pass decides, on the Python AST of a whole program,
which programs PyHard admits. It rejects by default: a module, a member of a module, a builtin
or a dunder is admitted only if an allowlist admits it (`Admission/Lists.lean`). Each rejection
says whether PyHard leaves the construct out by design or doesn't support it yet. pydyn, the
translator, stays faithful to CPython.

Some by-design restrictions need facts that only an analysis finds, e.g. `is` on two ints. The
verdict lists them, per module, as unchecked: a later stage must check them.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange)
open StrataPython (stmt)

public section

/-- A module of the program: its dotted name and its statements. The rules key the AST's nodes by
their source positions, so the pass requires that no two names, import aliases, parameters or
class statements start at one byte, as CPython's parser gives them; it rejects a module whose AST breaks this
(`sharedStarts`). -/
structure Module where
  name : String
  stmts : Array (stmt SourceRange)
  /-- Whether the module is a package's `__init__`, named by the package. -/
  isPackage : Bool := false

/-- A by-design restriction that needs an analysis to decide. -/
inductive AnalysisRule where
  /-- A first write of an attribute after the object is built, through any receiver that the
  syntactic rule doesn't decide, e.g. `self.x`, `cls.x` or an alias of a class. -/
  | firstWriteAfterInit
  /-- A change to the keys of a dict or set inside a loop over it, after which the loop takes
  another step, so that CPython raises RuntimeError. -/
  | mutationDuringIteration
  /-- Iteration through `__getitem__` without `__iter__`. -/
  | getitemIteration
  /-- A TypedDict operation that changes the declared shape. -/
  | typedDictShape
  /-- A write to a class attribute that changes its kind, e.g. a method replaced by a number
  (POMAD §4.9). -/
  | kindChange
  deriving DecidableEq, Repr, Inhabited

/-- The rule's ID in the verdict. -/
def AnalysisRule.id : AnalysisRule → String
  | .firstWriteAfterInit => "first-write-after-init"
  | .mutationDuringIteration => "mutation-during-iteration"
  | .getitemIteration => "getitem-iteration"
  | .typedDictShape => "typed-dict-shape"
  | .kindChange => "kind-change"

/-- Every analysis-based rule. -/
def AnalysisRule.all : List AnalysisRule :=
  [.firstWriteAfterInit, .mutationDuringIteration, .getitemIteration,
   .typedDictShape, .kindChange]

/-- An analysis-based rule that nothing checked for a module, and why. -/
structure Unchecked where
  module : String
  rule : AnalysisRule
  reason : String

/-- The admission pass's verdict on a program. -/
structure Verdict where
  rejections : Array Rejection
  /-- The analysis-based rules still to be checked, per module of an admitted program. -/
  unchecked : Array Unchecked

/-- Whether the program is admitted: no rejection. -/
def Verdict.admitted (v : Verdict) : Bool := v.rejections.isEmpty

/-! ## Import cycles -/

/-- The program modules that `m` imports, which run or are read when the import runs. `import
a.b` imports `a` and `a.b`, and a relative import is resolved against `m`'s package. A module
that imports itself is kept. An enclosing package that is only on the way to a submodule is left
out when it is `m` itself or one of `m`'s packages: it is already imported, and its namespace is
not read. `import a.b` binds `a`, so that one is kept unless it is `m`. -/
def importsOf (names : Std.HashSet String) (m : Module) (ns : Array Node) : List String :=
  let prefixes (p : String) : List String :=
    let segs := p.splitOn "."
    (List.range (segs.length - 1)).map fun i => ".".intercalate (segs.take (i + 1))
  let package := if m.isPackage then m.name else ".".intercalate ((m.name.splitOn ".").dropLast)
  let enclosing := m.name :: prefixes m.name
  let onTheWay (ps : List String) := ps.filter (!enclosing.contains ·)
  let resolve (level : Nat) (rel : String) : String :=
    if level == 0 then rel
    else
      let segs := (package.splitOn ".").filter (!·.isEmpty)
      let base := ".".intercalate (segs.take (segs.length + 1 - level))
      if rel.isEmpty then base else if base.isEmpty then rel else s!"{base}.{rel}"
  let targets := ns.toList.flatMap fun
    | .stmt (.Import _ as) => as.val.toList.flatMap fun
      | .mk_alias _ n a =>
        let bound := if a.val.isNone then ((n.val.splitOn ".").take 1).filter (· != m.name) else []
        n.val :: bound ++ onTheWay (prefixes n.val)
    | .stmt (.ImportFrom _ mod as level) =>
      let p := resolve ((level.val.map (·.value.toNat)).getD 0) ((mod.val.map (·.val)).getD "")
      let members := as.val.toList.map fun | .mk_alias _ n _ => s!"{p}.{n.val}"
      -- `p` is read unless every name is a submodule of it.
      let read := if members.all names.contains then onTheWay [p] else [p]
      read ++ onTheWay (prefixes p) ++ members
    | _ => []
  (targets.filter names.contains).eraseDups

/-- The modules of `graph` (each with the program modules it imports) that lie on an import cycle:
those that their own imports reach. They are found from the graph's strongly connected parts, by
two searches (Kosaraju's): one in the imports' direction gives an order of the modules, and one
against it, in the reverse of that order, gives each part. A module lies on a cycle when its part
holds another module too, or when it imports itself. Each search visits each module and each
import once, so `bound` steps suffice; were they to run out, every module would count. -/
def cyclicModules (graph : Std.HashMap String (List String)) : Std.HashSet String := Id.run do
  let modules : Array String := graph.fold (fun acc m _ => acc.push m) #[]
  let bound := modules.size + graph.fold (fun n _ ds => n + ds.length) 0 + 1
  let all : Std.HashSet String := modules.foldl (·.insert ·) {}
  -- The first search: the modules in the order in which their searches finish.
  let mut done : Std.HashSet String := {}
  let mut order : Array String := #[]
  for root in modules do
    if done.contains root then continue
    done := done.insert root
    let mut stack : Array (String × List String) := #[(root, graph.getD root [])]
    for _ in [0:2 * bound] do
      let some (k, ds) := stack.back? | break
      match ds with
      | [] =>
        stack := stack.pop
        order := order.push k
      | d :: rest =>
        stack := stack.pop.push (k, rest)
        if !done.contains d then
          done := done.insert d
          stack := stack.push (d, graph.getD d [])
    if !stack.isEmpty then return all
  -- The second search, against the imports, in the reverse finishing order: each finds one part.
  let importers : Std.HashMap String (Array String) := graph.fold (fun acc m ds =>
    ds.foldl (fun acc d => acc.alter d (·.getD #[] |>.push m)) acc) {}
  let mut part : Std.HashMap String Nat := {}
  let mut sizes : Array Nat := #[]
  for root in order.reverse do
    if part.contains root then continue
    let id := sizes.size
    part := part.insert root id
    let mut size := 1
    let mut work := #[root]
    for _ in [0:bound] do
      let some k := work.back? | break
      work := work.pop
      for d in importers.getD k #[] do
        if !part.contains d then
          part := part.insert d id
          size := size + 1
          work := work.push d
    if !work.isEmpty then return all
    sizes := sizes.push size
  return modules.foldl (fun s m =>
    if (graph.getD m []).contains m || ((part[m]?).bind (sizes[·]?)).any (· > 1) then s.insert m
    else s) {}

/-! ## The pass -/

/-- The verdict on a program. `specs` gives the modules that PySpec specs declare, with the
names each spec declares. -/
def check (modules : Array Module) (specs : List (String × List String) := []) : Verdict :=
  -- Before any table is built from the specs, the spec of a CPython module without a list of
  -- admitted members is dropped (`readsModelOf`), and one with a list (`stdlibSpecMembers?`)
  -- keeps only those members.
  let specs := (specs.filter (readsModelOf ·.1)).map fun (m, names) =>
    (m, names.filter fun n => (stdlibSpecMembers? m).all (·.contains n))
  let walked := modules.map fun m => (m, nodes m.stmts)
  -- A program module admits the names it binds, except any name that one of its imports binds
  -- (it would re-export another module's members unchecked).
  let own := walked.toList.map fun (m, _) =>
    let bs := (scopeBindings m.stmts).toList
    let imported : Std.HashSet String :=
      bs.foldl (fun s b => if b.fromImport then s.insert b.name else s) {}
    (m.name, (bs.filter (!imported.contains ·.name)).map (·.name))
  -- The errors that CPython's compiler raises, which the scope pass reports, as CPython's symbol
  -- table and compiler do.
  -- A module whose names, import aliases or parameters don't start at bytes of their own, which
  -- CPython's parser gives them, is rejected before the rules key them by their starts
  -- (`sharedStarts`).
  let sharedStartErrors := modules.flatMap fun m =>
    (sharedStarts (AstWalk.nodes m.stmts)).map fun r =>
      ({ rule := .unmodelledSyntax, module := m.name, range := r,
         message := "the AST has two nodes at one source position, which the pass can't tell apart" } : Rejection)
  let compileErrors := sharedStartErrors ++ modules.flatMap fun m =>
    (StrataPython.Dyn.PyScope.analyze m.stmts).syntaxErrors.map (fun d =>
      ({ rule := .syntaxError, module := m.name, message := d.message, range := d.range } : Rejection)) ++
    (debugBindings m.stmts).map fun r =>
      ({ rule := .syntaxError, module := m.name, range := r,
         message := "a binding of __debug__, which CPython's compiler refuses" } : Rejection)
  let infos := walked.map fun (m, ns) =>
    ({ name := m.name, isPackage := m.isPackage, stmts := m.stmts, nodes := ns,
       scope := bindingMap (scopeBindings m.stmts) } : ModuleInfo)
  let p := programInfo infos (specs := specs)
  let names : Std.HashSet String := modules.foldl (·.insert ·.name) {}
  let graph : Std.HashMap String (List String) :=
    walked.foldl (fun g (m, ns) => g.insert m.name (importsOf names m ns)) {}
  let cyclic : Std.HashSet String := cyclicModules graph
  let perModule := compileErrors ++ (walked.zip infos).flatMap fun ((m, ns), mi) =>
    checkNames m.name (specs ++ own) m.stmts ns p.imports mi.scopes ++
      checkSyntax m.name m.stmts ++ checkShapes p mi ++ checkClasses p mi ++
      checkRebinding mi ++
      (if cyclic.contains m.name then
        -- Point at the first import of a module on the cycle.
        let deps := (graph.getD m.name []).filter cyclic.contains
        let r := ((ns.findSome? fun
          | .stmt s@(.Import ..) | .stmt s@(.ImportFrom ..) =>
            if (importsOf names m #[.stmt s]).any (fun t => t == m.name || deps.contains t) then
              some s.ann else none
          | _ => none)).getD SourceRange.none
        #[{ rule := .importCycle, module := m.name, range := r,
            message := s!"{m.name} imports in a cycle" }]
      else #[])
  let rejections := (perModule.toList.mergeSort fun a b =>
    a.module < b.module || (a.module == b.module && a.range.start.byteIdx ≤ b.range.start.byteIdx)).toArray
  let unchecked := if !rejections.isEmpty then #[] else
    modules.flatMap fun m => AnalysisRule.all.toArray.map fun rule =>
      { module := m.name, rule, reason := "the pass runs no analysis yet" }
  { rejections, unchecked }

/-- `r` as `range reason rule: construct`, the range as `line:col-line:col` given `fileMap`. -/
def Rejection.format (fileMap : Option Lean.FileMap) (r : Rejection) : String :=
  let reason := match r.reason with
    | .byDesign => "by design"
    | .notYet => "not yet"
  s!"{StrataPython.Dyn.PyScope.formatRange fileMap r.range} {reason} {r.rule.id}: {r.message}"

end

end StrataPython.Admission
