/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Names
public import StrataPython.Admission.Nesting
public import StrataPython.Admission.Classes
public import StrataPython.Admission.Typing
public import StrataPython.Admission.Restrictions
public import StrataPython.Admission.Members
public import StrataPython.Admission.BuiltinsProps
public import StrataPython.Admission.Syntax
public import StrataPython.Admission.SyntaxProps
public import StrataPython.Admission.RestrictionsProps
public import StrataPython.Admission.Analysis
public import StrataPython.Admission.Facts
public import StrataPython.Dyn.Scope

/-! # The admission pass

PyHard admits a subset of Python. This pass decides, on the Python AST of a whole program,
which programs PyHard admits. It rejects by default: a module, a member of a module, a builtin
or a dunder is admitted only if a list admits it: the list of builtins and modules' members
(`Admission/Builtins.lean`) or the lists of dunders (`Admission/Lists.lean`). Each rejection
says whether PyHard leaves the construct out by design or doesn't support it yet. pydyn, the
translator, stays faithful to CPython.

Some by-design restrictions need facts that only an analysis finds, e.g. a dict changed while it is
iterated. For a program that passes the syntactic rules, the pass runs PyLate v0 on each module
(`Admission/Analysis.lean`). A violation that PyLate v0 finds for certain rejects the program.
Otherwise the verdict lists each such rule as unchecked, with the reason, and a later stage must
check it: nothing proves that PyLate v0's analysis covers CPython 3.12's runs.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange)
open StrataPython (stmt)

public section

/-- A module of the program: its dotted name, its statements and its source text. The rules key the
AST's nodes by their source positions, nest them by their ranges and compare positions for order,
and the pass trusts nothing about those positions: it rejects source texts whose positions the
exporter gets wrong, and checks that the ranges nest as the tree does. It rejects a module that
comes without its text, or whose text has a carriage return that no line feed follows, or a coding
declaration of an encoding that may decode the text otherwise than UTF-8 does
(`sourceFormProblems`). Without these, the exporter's positions are the nodes' byte offsets in the
text, except after a byte order mark, which puts every position of the first line three bytes before
its text; that keeps every comparison of positions that the rules make. It rejects a module whose
statements, expressions, parameters, import aliases, blocks of statements and `except` clauses don't
nest, by their ranges, as the tree nests them, or don't lie in their order, or whose nodes start at
or after the end of the node that holds them, beyond what CPython's parser and the verify command's
call rewrite give (`nestingProblem?`). And it rejects a module where two names, import aliases,
parameters, `def` or `class` statements, lambdas or comprehensions start at one byte, which
CPython's parser never gives (`sharedStarts`). The verdict is about these statements: that they mean
what `source` means is a trusted assumption of a caller that rewrites them, not of the pass. -/
structure Module where
  name : String
  stmts : Array (stmt SourceRange)
  /-- Whether the module is a package's `__init__`, named by the package. -/
  isPackage : Bool := false
  /-- The module's source text. The pass checks `stmts` against it (`Module`), and PyLate v0 needs
  it for its line numbers. -/
  source : String := ""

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
  /-- A write or delete of an attribute of a class object after its class statement, through a
  receiver that the syntactic rule doesn't resolve, e.g. `k.m = g` with a class in `k`. -/
  | classMemberWrite
  /-- A write to an instance attribute that changes its kind, e.g. a number replaced by a
  function (POMAD §4.9 keeps the kind of every entry). -/
  | instanceKindChange
  /-- A float NaN as a dict key or a set element: CPython finds it by identity only. -/
  | nanKey
  /-- A comprehension whose iteratee or filters have side effects, or that changes its source. -/
  | comprehensionEffects
  /-- A name of `getattr`, `hasattr` or `setattr` that the program computes. It must be one of a
  finite set of literals, each of which the rules admit as a literal name on that receiver
  (REFL-1). -/
  | computedAttributeName
  /-- A starred assignment target, `a, *b = e`, whose source isn't a builtin container: a tuple,
  list, dict, set, str or range (UNPK-1). -/
  | starredSource
  deriving DecidableEq, Repr, Inhabited

/-- The rule's ID in the verdict. -/
def AnalysisRule.id : AnalysisRule → String
  | .firstWriteAfterInit => "first-write-after-init"
  | .mutationDuringIteration => "mutation-during-iteration"
  | .getitemIteration => "getitem-iteration"
  | .typedDictShape => "typed-dict-shape"
  | .classMemberWrite => "class-member-write"
  | .instanceKindChange => "instance-kind-change"
  | .nanKey => "nan-key"
  | .comprehensionEffects => "comprehension-effects"
  | .computedAttributeName => "computed-attribute-name"
  | .starredSource => "starred-source"

/-- Every analysis-based rule. -/
def AnalysisRule.all : List AnalysisRule :=
  [.firstWriteAfterInit, .mutationDuringIteration, .getitemIteration, .typedDictShape,
   .classMemberWrite, .instanceKindChange, .nanKey, .comprehensionEffects, .computedAttributeName,
   .starredSource]

/-- `AnalysisRule.all` lists every analysis-based rule, so that the verdict on an admitted
program lists each one, for each module, as checked or unchecked. -/
theorem AnalysisRule.mem_all (r : AnalysisRule) : r ∈ AnalysisRule.all := by
  cases r <;> simp [AnalysisRule.all]

/-- An analysis-based rule that nothing checked for a module, and why. -/
structure Unchecked where
  module : String
  rule : AnalysisRule
  reason : String

/-- An analysis-based rule that is checked for a module; no rule that only PyLate v0 decides is
(`analysisVerdict`). -/
structure Checked where
  module : String
  rule : AnalysisRule

/-- Whether only PyLate v0's analysis decides the rule, apart from the violations that it finds
for certain. -/
def AnalysisRule.decidedByPyLate : AnalysisRule → Bool
  | .firstWriteAfterInit | .mutationDuringIteration | .getitemIteration | .typedDictShape
  | .classMemberWrite => true
  | _ => false

/-- Why a rule that only PyLate v0 decides is unchecked: PyLate v0's results are hints, which a
later stage must check before it relies on them. -/
def hintReason : String :=
  "it rests on PyLate v0's analysis, which nothing proves covers CPython 3.12's runs"

/-- The admission pass's verdict on a program. -/
structure Verdict where
  rejections : Array Rejection
  /-- The analysis-based rules still to be checked, per module of an admitted program. -/
  unchecked : Array Unchecked
  /-- The analysis-based rules that are checked, per module of an admitted program. -/
  checked : Array Checked := #[]
  /-- The facts for the translator, per module of an admitted program (`factsOf`). -/
  facts : Array (String × Dyn.Facts) := #[]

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

/-! ## The analysis-based rules -/

/-- The kinds of PyLate v0's obligations that are findings: a construct that a rule rejects by
design. Each kind is given with the analysis-based rule it is about and the rule it rejects as. -/
def findings : List (String × AnalysisRule × Rule) :=
  [("keys-changed", .mutationDuringIteration, .mutationDuringIteration),
   ("getitem-iteration", .getitemIteration, .getitemIteration),
   ("store-outside-layout", .firstWriteAfterInit, .rigidShapes),
   ("init-missing", .firstWriteAfterInit, .rigidShapes),
   ("shape-break", .typedDictShape, .typedDictShape)]

/-- The analysis-based rule that a finding of `kind` is about, and the rule it rejects as. -/
def findingRule (kind : String) : Option (AnalysisRule × Rule) :=
  (findings.find? (·.1 == kind)).map (·.2)

/-- The kinds of PyLate v0's obligations under which it can't check any rule: the run skipped or
summarized code the program runs there, e.g. a method of an unknown value, or the `__str__`
that an f-string calls. -/
def skippingKinds : List String :=
  ["dispatch-any", "deferred-dispatch", "special-method", "skipped-user-code", "external-havoc"]

/-- The kinds of PyLate v0's obligations under which it can't check `rule`: they assume what the
rule is about, or the run skipped code. -/
def uncheckingKinds : AnalysisRule → List String
  | .mutationDuringIteration => ["iteration-keys", "keys-maybe-changed"] ++ skippingKinds
  | .firstWriteAfterInit => ["init-conditional", "store-maybe-outside-layout"] ++ skippingKinds
  | .typedDictShape => ["key-membership"] ++ skippingKinds
  | _ => skippingKinds

/-- Whether some rule can be checked under an obligation of `kind`: a later stage checks the
obligation (`factsStandUnder`), or it leaves only some rules unchecked (`uncheckingKinds`). Any
other kind, e.g. `stub-contract` or `param-exact-class`, is an assumption that nothing checks. -/
def checkableUnder (kind : String) : Bool :=
  factsStandUnder kind || AnalysisRule.all.any fun rule => (uncheckingKinds rule).contains kind

/-- Why PyLate v0 never decides `rule`, if it doesn't. -/
def pyLateNeverChecks : AnalysisRule → Option String
  | .instanceKindChange | .nanKey | .comprehensionEffects | .computedAttributeName | .starredSource =>
    some "PyLate v0 doesn't check it"
  | _ => none

/-- The rejections, the unchecked rules and the checked rules of module `m`, from PyLate v0's run on
it. A violation that the run finds for certain rejects the module, also when the run spends its
budget, if the run found it while it analysed the module's statements or a root function, and
finished that part before the budget ran out (`PyLateRun.outOfBudget`). Otherwise every rule is unchecked.
When PyLate v0 doesn't analyse the module or spends its budget, every rule is unchecked for that
reason. Otherwise a rule that only PyLate v0 decides is unchecked for `hintReason`, since
nothing proves that PyLate v0's analysis covers CPython 3.12's runs, and any other rule for the
reason why the run gives no results, e.g. that it has an obligation of a kind
that neither `checkableUnder` nor `isRootParameterKind` accepts; when the run gives results, it is
unchecked because PyLate v0 doesn't check it (`pyLateNeverChecks`). -/
def analysisVerdict (m : String) (run : PyLateRun) :
    Array Rejection × Array Unchecked × Array Checked :=
  -- Every rule unchecked: after a run that gave results, one that only PyLate v0 decides for
  -- `hintReason` and any other for `reason`; without a run's results, every rule for `reason`.
  let unchecked (reason : String) (ran : Bool := true) :
      Array Rejection × Array Unchecked × Array Checked :=
    (#[], AnalysisRule.all.toArray.map fun rule =>
      { module := m, rule, reason := if ran && rule.decidedByPyLate then hintReason else reason }, #[])
  -- The rejections of the findings among `obligations`.
  let findingRejections (obligations : List PyLateObligation) : Array Rejection :=
    obligations.toArray.filterMap fun o =>
      (findingRule o.kind).map fun (_, rule) =>
        ({ rule, module := m, message := o.detail, range := o.range } : Rejection)
  match run with
  | .refused rules =>
    unchecked s!"PyLate v0 doesn't analyse the module: {", ".intercalate (rules.take 3)}" (ran := false)
  | .outOfBudget finished =>
    -- A finding of a part of the run that it finished before the budget ran out, the module's
    -- statements or a root function, rejects; nothing of the part in which it ran out counts.
    let rejections := findingRejections finished
    if !rejections.isEmpty then (rejections, #[], #[])
    else unchecked "PyLate v0's run spent its budget" (ran := false)
  | .ran obligations guaranteed unreached stateless _ =>
    -- A finding rejects, whatever else the run left out.
    let rejections := findingRejections obligations
    if !rejections.isEmpty then (rejections, #[], #[])
    else if !guaranteed.isEmpty then
      unchecked "PyLate v0's run has no states after a guaranteed error, a name that is never bound, or a violated annotation"
    else if !unreached.isEmpty then
      unchecked s!"PyLate v0 didn't analyse {", ".intercalate (unreached.take 3)}"
    else
      let kinds := (obligations.map (·.kind)).eraseDups.mergeSort (· ≤ ·)
      match kinds.filter (fun k => !checkableUnder k && !isRootParameterKind k) with
      | ks@(_ :: _) =>
        unchecked s!"PyLate v0 assumes what no later stage checks: {", ".intercalate (ks.take 3)}"
      | [] =>
      if !stateless.isEmpty then
        unchecked "PyLate v0's run has no state at a statement that CPython may run"
      else
        (#[], AnalysisRule.all.toArray.map fun rule =>
          { module := m, rule, reason := (pyLateNeverChecks rule).getD hintReason }, #[])

/-! ## The pass -/

/-- The classes among `specClasses`, given as the module, the class and the names of its bases,
that derive from an exception class: a builtin one, or another of them. A base `B` names the class
`B` of the same module, and a base `a.B` the class `B` of module `a`. Computed as a fixpoint, which
each round grows by a class or ends. -/
def specExceptionClasses (specClasses : List (String × String × List String)) :
    Std.HashSet (String × String) := Id.run do
  let ref (m b : String) : String × String :=
    match (b.splitOn ".").reverse with
    | [x] => (m, x)
    | x :: rest => (".".intercalate rest.reverse, x)
    | [] => (m, b)
  let mut found : Std.HashSet (String × String) := {}
  for _ in [0:specClasses.length + 1] do
    let more := specClasses.filter fun (m, c, bases) =>
      !found.contains (m, c) &&
        bases.any fun b => isBuiltinExceptionName b || found.contains (ref m b)
    if more.isEmpty then break
    found := more.foldl (fun s (m, c, _) => s.insert (m, c)) found
  return found

/-- The rejections of module `mi`'s type aliases (`TypingEnv.typeAliases`). CPython 3.12
evaluates an alias's value at once, as it evaluates an annotation, so each problem that the
annotation rules find in the value (`annotationEvalProblems`) rejects it as in an annotation, e.g.
`B = Dict[int]`, or `C = B[str]` after `B = List[int]`. -/
def checkTypeAliasValues (p : ProgramInfo) (typing : TypingEnv) (mi : ModuleInfo) :
    Array Rejection :=
  (typing.typeAliases mi).flatMap fun (t, v) =>
    (annotationEvalProblems p mi.name v).map fun (r, why, raises) =>
      if raises then
        { rule := .annotations, module := mi.name, range := r
          message := s!"the type alias {t}, whose value CPython 3.12 can't evaluate: {why}" }
      else
        { rule := .unmodelledMember, module := mi.name, range := r
          message := s!"the type alias {t}, whose value is a form that the rules don't model yet: {why}" }

/-- The verdict on a program. `specs` gives the modules that PySpec specs declare, with the
names each spec declares, and `specClasses` the classes they declare, as the module, the class
and the names of its bases. -/
def check (modules : Array Module) (specs : List (String × List String) := [])
    (specClasses : List (String × String × List String) := [])
    (keepStates : Bool := false) : Verdict :=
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
  -- A module whose names, import aliases, parameters, defs, classes, lambdas or comprehensions
  -- don't start at bytes of their own, which CPython's parser gives them, is rejected before the
  -- rules key them by their starts (`sharedStarts`).
  -- A module whose source text the exporter's positions may not match is rejected too, and so is
  -- one whose positions don't nest as its tree does: the rules compare the positions to tell
  -- nodes apart and to nest them (`sourceFormProblems`, `nestingProblem?`).
  let sharedStartErrors := modules.flatMap fun m =>
    let nodes := AstWalk.nodes m.stmts
    let rej (r : SourceRange) (message : String) : Rejection :=
      { rule := .unmodelledSyntax, module := m.name, range := r, message }
    let form := (sourceFormProblems m.stmts m.source).map fun (r, why) =>
      rej r s!"{why}, so the pass can't trust the AST's positions"
    let nesting := ((nestingProblem? m.stmts nodes.size).map fun (r, why) =>
      rej r s!"{why}, so the pass can't trust the AST's positions").toArray
    form ++ nesting ++ (sharedStarts nodes).map fun r =>
      rej r "the AST has two nodes at one source position, which the pass can't tell apart"
  let compileErrors := sharedStartErrors ++ modules.flatMap fun m =>
    (StrataPython.Dyn.PyScope.analyze m.stmts).syntaxErrors.map (fun d =>
      ({ rule := .syntaxError, module := m.name, message := d.message, range := d.range } : Rejection)) ++
    (debugBindings m.stmts).map fun r =>
      ({ rule := .syntaxError, module := m.name, range := r,
         message := "a binding of __debug__, which CPython's compiler refuses" } : Rejection)
  -- A program module hides an outside module of its name, or of its package's name, but the
  -- rules and PyLate v0 model the outside one: CPython's own modules, the admitted modules, which
  -- PyLate v0 also knows by name, and the spec modules. A program package also hides the spec
  -- modules inside it, e.g. a package `lib` hides the spec module `lib.sub`.
  let modelled : List String := admittedModules.map (·.1) ++ specs.map (·.1)
  let shadowing := modules.filterMap fun m =>
    let range := ((m.stmts[0]?).map (·.ann)).getD SourceRange.none
    let top := (m.name.splitOn ".").headD m.name
    let message := if cpythonModulesSet.contains top then
        some s!"the program module {m.name} hides CPython's module {top}"
      else (modelled.find? fun x =>
          m.name == x || m.name.startsWith (x ++ ".") || x.startsWith (m.name ++ ".")).map fun x =>
        s!"the program module {m.name} hides the module {x}, which the pass models"
    message.map fun message => ({ rule := .rebinding, module := m.name, range, message } : Rejection)
  let infos := walked.map fun (m, ns) =>
    let scopes := scopeTable ns
    ({ name := m.name, isPackage := m.isPackage, stmts := m.stmts, nodes := ns,
       scope := bindingMap (scopeBindings m.stmts), scopes,
       globalStores := (globalStoreBindings ns scopes).foldl (·.insert ·.name) {},
       ifBranches := ifBranchAssignments m.stmts } : ModuleInfo)
  -- Importing the program module `p.q` binds `q` in the package `p`, whatever `p` binds it to. So
  -- `p` may bind `q` only by importing that submodule, and may not read `q` as a builtin.
  let programModules : Std.HashSet String := modules.foldl (·.insert ·.name) {}
  let submoduleNames := ((walked.zip infos).filter (·.1.1.isPackage)).flatMap fun ((m, ns), mi) =>
    let binds := scopeBindings m.stmts ++ globalStoreBindings ns mi.scopes
    let bound : Std.HashSet String := binds.foldl (·.insert ·.name) {}
    let rej r message : Rejection := { rule := .rebinding, module := m.name, range := r, message }
    let byBinding := binds.filterMap fun b =>
      if !programModules.contains s!"{m.name}.{b.name}" then none
      else match b.source with
        -- `from . import q` is a relative import, which `unmodelled-module` rejects.
        | .importMember pm y => if (pm == m.name || pm.isEmpty) && y == b.name then none
          else some (rej b.range s!"{b.name}, which importing the submodule {m.name}.{b.name} also binds in {m.name}")
        | _ => some (rej b.range s!"{b.name}, which importing the submodule {m.name}.{b.name} also binds in {m.name}")
    -- A read of `q` that no scope binds raises NameError only until something imports `p.q`. So
    -- does a read in a class's own body before the class binds `q` (`Locals.mayBeModule`).
    let byRead := (ns.zip (enclosingLocals ns mi.scopes)).filterMap fun
      | (.expr (.Name r x ctx), loc) =>
        if isWrite ctx || bound.contains x.val || !programModules.contains s!"{m.name}.{x.val}" then
          none
        else if allBuiltinsSet.contains x.val then
          some (rej r s!"the builtin {x.val}, which importing the submodule {m.name}.{x.val} rebinds in {m.name}")
        else if !loc.contains x.val then
          some (rej r s!"{x.val}, which no scope binds, but which importing the submodule {m.name}.{x.val} binds in {m.name}")
        else if loc.mayBeModule x.val then
          some (rej r s!"{x.val}, read in a class body that also binds it, which may still get what importing the submodule {m.name}.{x.val} binds in {m.name}")
        else none
      | _ => none
    byBinding ++ byRead
  let specExceptions := specExceptionClasses specClasses
  let specMembers : Std.HashSet (String × String) := specs.foldl (fun s (m, ns) =>
    ns.foldl (fun s n => s.insert (m, n)) s) {}
  let p := programInfo infos specMembers specExceptions (specs := specs)
  let typing := typingEnv p
  let names := programModules
  let graph : Std.HashMap String (List String) :=
    walked.foldl (fun g (m, ns) => g.insert m.name (importsOf names m ns)) {}
  let cyclic : Std.HashSet String := cyclicModules graph
  -- The program modules that another program module imports.
  let imported : Std.HashSet String := modules.foldl (fun s m =>
    (graph.getD m.name []).foldl (fun s t => if t == m.name then s else s.insert t) s) {}
  -- A read `m.x` of a program module `m` must name a binding that `m` makes once at its top level,
  -- outside compound statements (`boundOnceAtTopLevel`): otherwise the read may raise
  -- AttributeError, whose `obj` hands the program the module as a value.
  let ownOnce : List (String × List String) := List.map
    (fun (x : String × List String) => (x.1, x.2.filter (boundOnceAtTopLevel p x.1))) own
  -- ImportError joins the program's type set (`conditionalTypes`) when an import may fail: a
  -- `from m import y` of a program module that doesn't bind `y` once at its top level, or an
  -- import cycle.
  let importErrors := !cyclic.isEmpty || walked.any fun (_, ns) => ns.any fun
    | .stmt (.ImportFrom _ pm ys _) =>
      let pm := (pm.val.map (·.val)).getD ""
      programModules.contains pm && ys.val.any fun
        | .mk_alias _ y _ =>
          !programModules.contains s!"{pm}.{y.val}" && !boundOnceAtTopLevel p pm y.val
    | _ => false
  let members := memberFacts p infos importErrors
  let perModule := compileErrors ++ shadowing ++ submoduleNames ++ (walked.zip infos).flatMap fun ((m, ns), mi) =>
    let c := nameContext m.name (specs ++ ownOnce) m.stmts ns p.imports
      ((typing.typeAliases mi).map (·.2.ann)) (imported.contains m.name) mi.scopes
    checkNamesWith c m.stmts ns ++ checkMembers p c mi members ++
      checkRestrictions p c m.stmts ns ++ checkSyntax m.name m.stmts ++
      checkAnnotationNames p m.name m.stmts ns mi.scopes ++ checkDefaults m.name m.stmts ns ++ checkShapes p mi ++ checkClasses p mi ++
      checkRebinding mi ++ checkTypingValues typing mi ++ checkTypeAliasValues p typing mi ++
      checkLateGlobals mi (imported.contains m.name) ++ checkModuleDeletes mi ++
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
  if !rejections.isEmpty then { rejections, unchecked := #[] } else
  -- The program passes the syntactic rules, so PyLate v0's analysis decides the violations that
  -- reject it, and the hints.
  -- PyLate v0 analyses each module alone, so it doesn't see the calls that other modules make. A
  -- module that another program module imports gets every rule that would be checked as unchecked.
  let runs := modules.map fun m => runPyLate m.source m.stmts keepStates
  let results := (modules.zip runs).map fun (m, run) =>
    let (rs, us, cs) := analysisVerdict m.name run
    if imported.contains m.name then
      let reason := "another program module imports it"
      (rs, us ++ cs.map (fun (c : Checked) => ({ module := c.module, rule := c.rule, reason } : Unchecked)),
        (#[] : Array Checked))
    else (rs, us, cs)
  let found := results.flatMap (·.1)
  if !found.isEmpty then { rejections := found, unchecked := #[] }
  else
    let facts := ((modules.zip runs).zip results).map fun ((m, run), (_, us, cs)) =>
      (m.name, factsOf m.source m.stmts (imported.contains m.name) run
        (cs.map (·.rule.id)) (us.map fun u => (u.rule.id, u.reason)))
    { rejections := #[], unchecked := results.flatMap (·.2.1), checked := results.flatMap (·.2.2),
      facts }

/-! ## The rules, for the docs -/

/-- The rule that a finding of PyLate v0 under `r` rejects as, if any. -/
def AnalysisRule.rejectsAs (r : AnalysisRule) : Option Rule :=
  ((findings.find? (·.2.1 == r)).map (·.2.2))

/-- The rules that only PyLate v0's findings decide: no syntactic rule rejects them. -/
def analysisOnlyRules : List Rule := [.mutationDuringIteration, .getitemIteration, .typedDictShape]

/-- Each rule that only PyLate v0's findings decide is the rule that some finding rejects as. -/
example : analysisOnlyRules.all (fun r => findings.any (·.2.2 == r)) := by decide

/-- What decides whether a program breaks `r`: the syntactic rules, PyLate v0's analysis (when a
finding rejects as `r`), or both. -/
def Rule.decidedBy (r : Rule) : String :=
  let byAnalysis := findings.any (·.2.2 == r)
  if analysisOnlyRules.contains r then "PyLate v0's analysis"
  else if byAnalysis then "the syntactic rules, and PyLate v0's analysis"
  else "the syntactic rules"

/-- What the rule is about, in a few words, for the docs. -/
def AnalysisRule.summary : AnalysisRule → String
  | .firstWriteAfterInit => "a first write of an attribute after the object is built, through a receiver that the syntactic rules don't decide, e.g. `self`, `cls` or an alias of a class, also of a builtin exception or a function object"
  | .mutationDuringIteration => "a change to the keys of a dict or set inside a loop over it that the loop then takes another step after, where CPython raises RuntimeError; a change right before a `break` keeps the rule"
  | .getitemIteration => "iteration through `__getitem__` without `__iter__`"
  | .typedDictShape => "a TypedDict operation that changes the declared shape"
  | .classMemberWrite => "a write or delete of a class object's attribute after its class statement, through a receiver that the syntactic rules don't resolve"
  | .instanceKindChange => "a write to an instance attribute that changes its kind"
  | .nanKey => "a float NaN as a dict key or a set element"
  | .comprehensionEffects => "a comprehension whose iteratee or filters have side effects, or that changes its source"
  | .computedAttributeName => "a name of `getattr`, `hasattr` or `setattr` that the program computes, which must be one of finitely many literals, each of which the rules admit as a literal name on that receiver"
  | .starredSource => "a starred assignment target whose source isn't a builtin container: a tuple, list, dict, set, str or range"

/-- Where the restriction comes from, as for `Rule.source`. -/
def AnalysisRule.source : AnalysisRule → String
  | .firstWriteAfterInit | .typedDictShape | .instanceKindChange => "POMAD §4.9"
  | .mutationDuringIteration => "CMPR-3"
  | .getitemIteration => "POMAD §5.5"
  | .classMemberWrite => "SHAPE-1"
  | .nanKey => "EQHS-4"
  | .comprehensionEffects => "CMPR-2; CMPR-3"
  | .computedAttributeName => "REFL-1"
  | .starredSource => "UNPK-1"

/-! ## The restrictions that the rules enforce

docs/PyHardInputRestrictions.md is "PyHard input restrictions, v2". Its §3 gives each
restriction an ID, such as `BIND-1`. Each rule names the IDs that it enforces, and
`restrictionStatus` says how far the pass enforces each ID. -/

/-- The restriction IDs of docs/PyHardInputRestrictions.md §3 that `r` enforces. -/
def Rule.enforces : Rule → List String
  | .dynamicCode => ["CGEN-1", "CGEN-4", "REFL-2"]
  | .dynamicImport => ["CGEN-9"]
  | .threadsSignals | .finalization | .rawMemory | .moduleValue | .classNamespace | .defaultAnnotation | .typingNameBinding
  | .importCycle | .exceptClause | .getitemIteration | .typedDictShape | .classCreation | .keysBinding => []
  | .builtinsModule => ["REFL-3"]
  | .introspection => ["REFL-2"]
  | .identity => ["EQHS-2", "EQHS-3"]
  | .hashing => ["EQHS-1"]
  | .annotations => ["ANNO-1"]
  | .rigidShapes => ["SHAPE-1", "CGEN-4", "REFL-2"]
  | .frozenClassGraph => ["SHAPE-3"]
  | .mroBypass => ["SHAPE-4"]
  | .metaclass => ["CGEN-1", "CGEN-3", "SHAPE-5"]
  | .rebinding => ["REFL-3"]
  | .unmodelledModule | .unmodelledMember => ["CGEN-9"]
  | .unmodelledBuiltin => ["REFL-2", "CGEN-5", "SHAPE-8"]
  | .unmodelledDunder => ["SHAPE-6", "REFL-2"]
  | .computedName => ["REFL-1"]
  | .computedBase => ["SHAPE-7"]
  | .userEquality => ["EQHS-1"]
  | .syntaxError => []
  | .nestedClass => ["CGEN-2"]
  | .functionDecorator => ["CGEN-5"]
  | .generator => ["CGEN-6"]
  | .coroutine => ["CGEN-7", "CMPR-5"]
  | .classDecorator => ["CGEN-8"]
  | .stubContract | .stubForwardReference => ["CGEN-10"]
  | .globalNonlocal => ["BIND-1"]
  | .walrus => ["BIND-2", "CMPR-2"]
  | .lambdaParameters => ["BIND-3"]
  | .classBody => ["SHAPE-2"]
  | .comprehensionShape => ["CMPR-1"]
  | .generatorExpression => ["CMPR-4"]
  | .slice => ["COLL-1"]
  | .dictUnpacking => ["COLL-2"]
  | .matchStatement => ["PATMAT-1"]
  | .typeParameters => ["ANNO-2"]
  | .valueConstant => ["VALS-1"]
  | .unmodelledSyntax => []
  | .mutationDuringIteration => ["CMPR-3"]

/-- The restriction IDs of docs/PyHardInputRestrictions.md §3 that `r` enforces. -/
def AnalysisRule.enforces : AnalysisRule → List String
  | .firstWriteAfterInit => ["SHAPE-1", "CGEN-10"]
  | .classMemberWrite | .instanceKindChange => ["SHAPE-1"]
  | .mutationDuringIteration => ["CMPR-3"]
  | .nanKey => ["EQHS-4"]
  | .comprehensionEffects => ["CMPR-2", "CMPR-3"]
  | .computedAttributeName => ["REFL-1", "REFL-2", "CGEN-4", "SHAPE-3", "SHAPE-4", "SHAPE-6", "EQHS-1"]
  | .starredSource => ["UNPK-1"]
  | .getitemIteration | .typedDictShape => []

/-- Every restriction ID of docs/PyHardInputRestrictions.md §3, in its order. -/
def restrictionIds : List String :=
  (List.range 10).map (s!"CGEN-{· + 1}") ++ (List.range 3).map (s!"REFL-{· + 1}") ++
  (List.range 3).map (s!"BIND-{· + 1}") ++ (List.range 8).map (s!"SHAPE-{· + 1}") ++
  (List.range 4).map (s!"EQHS-{· + 1}") ++ (List.range 5).map (s!"CMPR-{· + 1}") ++
  (List.range 2).map (s!"COLL-{· + 1}") ++ ["UNPK-1", "PATMAT-1"] ++
  (List.range 2).map (s!"ANNO-{· + 1}") ++ (List.range 2).map (s!"VALS-{· + 1}")

/-- How far the pass enforces a restriction. -/
inductive RestrictionStatus where
  /-- The syntactic rules reject every program that breaks it. -/
  | enforced
  /-- The syntactic rules reject every program that breaks its syntactic part. An analysis-based
  rule decides the rest; the verdict lists the rule as unchecked when PyLate v0 doesn't check it,
  and a later stage must check it then. -/
  | syntacticallyEnforced
  /-- The pass rejects only some of the programs that break it. -/
  | partlyEnforced
  /-- The pass rejects more than the restriction says, e.g. the cases that a relaxation admits. -/
  | stricter
  /-- The pass admits some programs that break the restriction, on purpose, and rejects every other
  program that breaks it. The note says which programs it admits and why that is sound. -/
  | looser
  /-- The pass admits some programs that break the restriction, and rejects others that keep it, as
  `stricter` does. The note says which programs and why. -/
  | looserAndStricter
  /-- An analysis-based rule decides it; the verdict lists the rule as unchecked when PyLate v0
  doesn't, and a later stage must check it. -/
  | checkedLater
  deriving DecidableEq, Repr

/-- The status in the docs' words. -/
def RestrictionStatus.text : RestrictionStatus → String
  | .enforced => "enforced"
  | .syntacticallyEnforced => "enforced syntactically; the analysis part is checked later"
  | .partlyEnforced => "partly enforced"
  | .stricter => "stricter"
  | .looser => "deliberately looser"
  | .looserAndStricter => "deliberately looser on one form, and stricter"
  | .checkedLater => "checked by a later stage"

/-- How far the pass enforces restriction `id`, with a note where its parts differ; `none` for an
ID that the pass doesn't know. -/
def restrictionStatus : String → Option (RestrictionStatus × String)
  | "CGEN-2" | "CGEN-3" | "CGEN-6" | "CGEN-7" | "BIND-1" | "BIND-2" | "BIND-3" | "SHAPE-2"
  | "SHAPE-5" | "SHAPE-8" | "EQHS-3" | "COLL-1" | "COLL-2" | "PATMAT-1" | "ANNO-2" =>
    some (.enforced, "")
  | "CGEN-4" | "SHAPE-3" | "SHAPE-4" | "EQHS-1" =>
    some (.syntacticallyEnforced, "except for an attribute name that the program computes, e.g. `setattr(o, n, v)`, which `computed-attribute-name` covers and nothing checks yet")
  | "VALS-2" => some (.enforced, "CPython 3.12's parser has no template strings, so the parser refuses every module with one")
  | "CMPR-1" => some (.looser, "a dict comprehension may have several `for` clauses whose targets are names or flat tuples of two or more names, all of them distinct, e.g. `{r + \"/\" + n: True for r, ns in xs for n in ns}`. The Python semantics runs these as CPython 3.12 does, and (L) (docs/PythonToDyn.md §11, Coverage) obliges the lowering to refuse, by an assertion that always fails, every comprehension that it can't encode. PyLate v0 doesn't analyse a module with one, so its analysis-based rules stay unchecked there")
  | "CGEN-1" => some (.stricter, "outside annotations, `type` is admitted only as `type(x)` with one argument, as an operand of `==` or `!=`. Any other use of `type` there, e.g. `t = type(x)`, `type(x) is A` or `isinstance(c, type)`, is rejected (`dynamic-code`)")
  | "REFL-3" => some (.partlyEnforced, "a class body may bind a builtin's name that it doesn't read outside its methods' bodies, e.g. a method `format`; every other binding of a builtin's name is rejected")
  | "CGEN-5" => some (.enforced, "`@classmethod` and `@staticmethod` are admitted as a method's only decorator, as `@property` is. A module-level `@staticmethod` and `staticmethod(f)` as a value are rejected: the restriction is about methods, and names them with `@property`'s setter")
  | "CGEN-8" => some (.enforced, "`slots=False` and `weakref_slot=False` are known arguments. `slots=True` is none: `@dataclass` then returns a new class, in which `super()` raises TypeError in CPython 3.12, and the restriction's reason excludes a decorator that replaces the class")
  | "CGEN-9" => some (.stricter, "a module of the program is analysed, and a library module needs a contract, a PySpec model. A library module without a model, e.g. `json`, `time`, `logging`, `datetime` or `botocore`, is rejected: the pass doesn't analyse its code. The members of `typing` and `dataclasses` that PyLate v0 models, e.g. `typing.List` and `dataclasses.dataclass`, are the exception: the pass's allowlist admits them without a model. Stricter than the row: of CPython's modules, the pass reads a model only of `sys` and `json`, and admits of `sys` the members that read a fact about the interpreter and of `json` `loads`, `dumps` and `JSONDecodeError`. It drops the model of any other CPython module, so `typing` and `dataclasses` keep the members that PyLate v0 models: `typing.TypeAlias` and `typing.Sequence` are rejected, also when a model describes them")
  | "CGEN-10" => some (.partlyEnforced, "a program's stub needs a return annotation whose type is closed: every value that the returned value can hold, through fields and subclasses, has a type that the rule follows to its end, with no `Any`, `object`, generic without type arguments, TypedDict, field without an annotation, or name that the rule doesn't follow. A stub's write footprint is not the pass's: POMAD v2 havocs what the arguments reach. The rule sees only the fields that a class's methods write, so first-write-after-init must check the other writes in every module, since a returned object may be written in any module that it reaches, and a later stage does when PyLate v0 doesn't")
  | "REFL-1" => some (.syntacticallyEnforced, "a literal name is checked as the access that the call makes: `getattr(o, \"a\")` and `hasattr(o, \"a\")` as the read `o.a`, and `setattr(o, \"a\", v)` as the write `o.a = v`, so the rules for `o.a` apply, except that a module as `o` is a module used as a value (`module-value`), e.g. `getattr(lib, \"sub\")`. The pass is stricter on two kinds of literal names, which it rejects: one that attribute syntax can't spell, e.g. `\"a-b\"`, and a private name `\"__x\"` inside a class, which CPython doesn't rename. `delattr` is rejected as not yet, since the Python semantics has no body for it, and with any name, as `del o.a` is. A computed name is the analysis-based rule computed-attribute-name, which PyLate v0 never checks, and a `setattr` with one in a method makes its class open for CGEN-10. The other three builtins are admitted only as callees. Stricter than the row: in a program that writes or reads an attribute by a computed name, a plain read and a `getattr(o, \"n\")` of a literal name that no type and no program class has are rejected, since its AttributeError, which PyLate v0 models, may not happen there")
  | "REFL-2" => some (.looserAndStricter, "the pass is looser on one form: a plain read of another module's attribute, e.g. `m.x`, is admitted: a program reads another module's constants and functions this way. It is stricter on dunders: the admitted dunder attributes and methods are those of PyLate v0's dispatch list, so e.g. `__length_hint__` and `__post_init__` are rejected, and `__init_subclass__` and `__set_name__` are rejected for soundness (SHAPE-6). `vars`, `globals`, `locals`, `__dict__`, `sys.modules` and writes to another module's attributes are rejected, except through an attribute name that the program computes, e.g. `getattr(o, n)`, which `computed-attribute-name` covers and nothing checks yet. Stricter than the row on members: a read of a builtin method or data attribute is admitted only if the list of builtins (`Admission/Builtins.lean`) holds it at every owner that the receiver may have, e.g. `x.hex()` on a value whose type the syntax doesn't show is rejected, since it may read `float.hex`; `K.mro`, a read `K.n` that no class of `K`'s MRO binds, an attribute of a program function, and a call of a builtin data attribute, e.g. `(1).real()`, are rejected; and a builtin, or a member of `sys` or `json`, whose admitted forms are only some of CPython's, e.g. `min`, `iter` or `json.loads`, is rejected other than as a callee")
  | "SHAPE-6" => some (.stricter, "the admitted dunder methods are those of PyLate v0's dispatch list, so the in-place operator methods are rejected, and so are the other dunders outside it, e.g. `__length_hint__` or `__post_init__`. Most of them are rejected only because PyLate v0 doesn't model them. `__init_subclass__` and `__set_name__` are rejected for soundness: CPython runs them inside `type.__new__`, after it fills the new class's `__class__` cell, but the translator fills the cell only after `__build_class__` returns (docs/PythonToDyn.md §6.7), so a method of the new class that they call may fail in the IR where CPython succeeds. Currently `class-body` and `function-decorator` also reject every way to reach `__set_name__`. A dunder method may still be set through an attribute name that the program computes, e.g. `setattr(C, n, f)`, which `computed-attribute-name` covers and nothing checks yet. A dunder read on a builtin value, function or class that the syntax shows, e.g. `[].__len__()`, `str.__len__(s)` or `iter.__call__`, is rejected too. So is one on a program class or an instance of one that no class body of its MRO binds before a class outside the program, e.g. `D.__len__` for `class D(list)` or a dataclass's generated `__init__`, and one on a value whose type the syntax doesn't show, e.g. `x.__len__()` on a parameter, also `self.__len__()` on a method's first parameter, which a call through the class may pass any value, other than on `super()` in a method")
  | "SHAPE-1" => some (.syntacticallyEnforced, "the syntactic rules decide writes through a name that resolves to a class or a module; first-write-after-init, class-member-write and instance-kind-change decide the others")
  | "SHAPE-7" => some (.enforced, "a base may stand for several classes: `X if c else Y`, or a name that each branch of one `if` statement at the module's top level binds, and every rule holds in each world. A class with more than 4 possible MROs, a base that the syntax can't enumerate, e.g. `class C(make())` or `class C(*bs)`, a PySpec model class as a base, alone or among several, a base whose layout and class creation the rules don't model, e.g. `int`, `bool` or `enum.Enum`, and a subscripted base other than `dict[…]`, `list[…]` or `set[…]`, or `List[T]`, `Set[T]` or `Dict[K, V]` whose arguments are builtin names other than those that start with `_`, `None`, program classes, and subscripted `list`, `dict`, `set`, `frozenset`, `tuple` or `type` (such as `type[int]`), are rejected (`computed-base`), e.g. `P[int]`, `B[str]` after `B = List[int]`, `Dict[int]` or `tuple[int]`, and so is a world in which CPython 3.12 fails to create the class (`class-creation`). The rules model the layouts of `object`, the builtin exceptions, `FrozenInstanceError`, the builtin collections such as `list` and `str`, their typing aliases such as `List[int]`, whose `__mro_entries__` adds `Generic`, `TypedDict`, and the program's classes, `__slots__` included, and the checks that `@dataclass` makes when it creates the class. So they decide the creation of every class of an admitted program, with one gap. A read of a name that nothing has bound yet when the class statement runs, e.g. `class C(P)` before `class P`, where CPython raises NameError, is not covered yet")
  | "EQHS-2" => some (.enforced, "by the trusted assumption of docs/PythonToDyn.md §6.10: no later stage decides `id(a) == id(b)` from object identity or lifetimes")
  | "CMPR-4" => some (.stricter, "a lazy builtin as the argument of another one, e.g. `enumerate(zip(xs, ys))`, is rejected: its consumer is then neither a `for` nor an eager builtin. A generator expression is admitted only as the sole argument of an eager builtin, so `sum((x for x in xs), 0)` and `sorted((x for x in xs), reverse=True)` are rejected. The `join` of a separator that isn't a string literal, e.g. `sep.join(map(str, xs))`, counts as no eager builtin, so a generator expression or a lazy builtin as its argument is rejected. A call of an eager builtin must also bind one of the forms that the list of builtins gives it, so e.g. `min(xs, default=0)` and `sorted(xs, key)` are rejected")
  | "EQHS-4" => some (.checkedLater, "")
  | "CMPR-2" => some (.checkedLater, "the walrus part is enforced: BIND-2 rejects every assignment expression")
  | "CMPR-3" => some (.checkedLater, "no syntactic rule decides it: PyLate v0 rejects a change to a dict or set when it finds that the loop certainly takes another step after it, and leaves the rest to a later stage; a change right before a `break`, where CPython raises nothing, keeps the rule; comprehension-effects, which nothing checks yet, decides a change to a comprehension's source")
  | "VALS-1" => some (.partlyEnforced, "a class body that is only `...`, e.g. `class E(Exception): ...`, is admitted: it does what `pass` does")
  | "CMPR-5" => some (.stricter, "the `asyncio` package is rejected as not yet (`coroutine`), also with a model, until an analysis decides the restriction's condition")
  | "UNPK-1" => some (.syntacticallyEnforced, "a starred target is admitted; whether its source is a builtin container is the analysis-based rule starred-source, which PyLate v0 never checks")
  | "ANNO-1" => some (.partlyEnforced, "only typing annotations that CPython 3.12 evaluates; every name that an annotation reads must be bound once, outside compound statements, before the annotation, and every member of another program module that it reads must be bound once at that module's top level, outside compound statements; the pass doesn't check ANNO-1's rules R1 to R7 yet")
  | _ => none

/-- The rules that enforce restriction `id`, as backquoted IDs. -/
def enforcingRules (id : String) : List String :=
  ((Rule.all.filter (·.enforces.contains id)).map (s!"`{·.id}`") ++
    (AnalysisRule.all.filter (·.enforces.contains id)).map (s!"`{·.id}`")).eraseDups

/-- The admission pass's status for each restriction, as a markdown table for the end of
docs/PyHardInputRestrictions.md, followed by the builtins that the pass admits and rejects. -/
def restrictionsTable : String :=
  let rows := restrictionIds.map fun id =>
    let (status, note) := match restrictionStatus id with
      | some (st, note) => (st.text, note)
      | none => ("unknown", "")
    let rules := match enforcingRules id with | [] => "none" | rs => ", ".intercalate rs
    s!"| {id} | {status} | {rules} | {note} |"
  let code (b : String) := s!"`{b}`"
  let denied := restrictionBuiltins.filterMap fun (b, row) =>
    (builtinDenied b).map fun r => s!"{code b}, which the row {row} lists but `{r.id}` rejects by design"
  let andList (xs : List String) : String := match xs.reverse with
    | [] => ""
    | [x] => x
    | x :: rest => s!"{", ".intercalate rest.reverse} and {x}"
  let withoutBody := andList (builtinsWithoutBody.map code)
  let others := notYetBuiltins.filter (!builtinsWithoutBody.contains ·)
  let types := andList (typeOnlyClasses.map (code ·.1))
  let builtins := s!"The pass admits the builtins that PyLate v0 models and those that this \
    document admits (`restrictionBuiltins`), except {", ".intercalate denied}, and \
    {withoutBody}, which the Python semantics has no body for yet. It rejects these other \
    builtins as not yet (`unmodelled-builtin`): {", ".intercalate (others.map code)}. \
    A by-design rule rejects the rest, e.g. `eval` (`dynamic-code`). The builtin exception classes \
    that PyLate v0 doesn't model, e.g. `TimeoutError`, are rejected as not yet too. Stricter than \
    this document: {types} are admitted only as types, e.g. \
    in an annotation or as the second argument of `isinstance` (`unmodelled-builtin`), and every \
    admitted builtin only in the call forms that the list of builtins gives it \
    (`StrataPython/Admission/Builtins.lean`), e.g. not `iter(f, sentinel)`."
  "\n".intercalate (["| Restriction | Status | Rules | Note |", "|---|---|---|---|"] ++ rows) ++ "\n\n" ++
    builtins ++ "\n"

/-- The rules of the admission pass, as two markdown tables for docs/PythonToDyn.md §11: the
rules that reject, and the analysis-based rules, of which the verdict lists those that only
PyLate v0 decides as unchecked. -/
def rulesTable : String :=
  let reasonText (r : Reason) := match r with | .byDesign => "by design" | .notYet => "not yet"
  let enforcesText (ids : List String) := match ids with | [] => "none" | ids => ", ".intercalate ids
  let rows := Rule.all.map fun r =>
    s!"| `{r.id}` | {r.summary} | {reasonText r.reason} | {r.decidedBy} | {enforcesText r.enforces} | {r.source} |"
  let analysis := AnalysisRule.all.map fun r =>
    let checkedBy := if (pyLateNeverChecks r).isSome
      then "never checked: the verdict always lists it as unchecked, and a later stage must check it"
      else "never checked: PyLate v0's results are hints, so the verdict always lists it as unchecked, and a later stage must check it; a violation that PyLate v0 finds for certain rejects"
    let rejects := (r.rejectsAs.map fun x => s!"`{x.id}`").getD "none"
    s!"| `{r.id}` | {r.summary} | {checkedBy} | {rejects} | {enforcesText r.enforces} | {r.source} |"
  "\n".intercalate (["The rules that reject a program:", "",
    "| Rule | What it rejects | Reason | Decided by | Enforces | Source |", "|---|---|---|---|---|---|"] ++ rows ++
    ["", "The analysis-based rules, which are by design; the verdict lists each that only PyLate v0 decides as unchecked:", "",
     "| Rule | What it is about | Checked by | A finding rejects as | Enforces | Source |", "|---|---|---|---|---|---|"] ++
    analysis) ++ "\n"

/-- `r` as `range reason rule: construct`, the range as `line:col-line:col` given `fileMap`. -/
def Rejection.format (fileMap : Option Lean.FileMap) (r : Rejection) : String :=
  let reason := match r.reason with
    | .byDesign => "by design"
    | .notYet => "not yet"
  s!"{StrataPython.Dyn.PyScope.formatRange fileMap r.range} {reason} {r.rule.id}: {r.message}"

end

end StrataPython.Admission
