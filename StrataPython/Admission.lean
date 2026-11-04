/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Names
public import StrataPython.Admission.Nesting
public import StrataPython.Admission.Classes
public import StrataPython.Admission.Syntax
public import StrataPython.Admission.SyntaxProps
public import StrataPython.Admission.Analysis
public import StrataPython.Admission.Facts
public import StrataPython.Dyn.Scope

/-! # The admission pass

PyHard admits a subset of Python. This pass decides, on the Python AST of a whole program,
which programs PyHard admits. It rejects by default: a module, a member of a module, a builtin
or a dunder is admitted only if an allowlist admits it (`Admission/Lists.lean`). Each rejection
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
  | .kindChange => true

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

/-- The rejections, the unchecked rules and the checked rules of module `m`, from PyLate v0's run on
it. A violation that the run finds for certain rejects the module, also when the run spends its
budget, if the run found it while it analysed the module's statements or a root function, and
finished that part before the budget ran out (`PyLateRun.outOfBudget`). Otherwise every rule is unchecked.
When PyLate v0 doesn't analyse the module or spends its budget, every rule is unchecked for that
reason. Otherwise a rule that only PyLate v0 decides is unchecked for `hintReason`, since
nothing proves that PyLate v0's analysis covers CPython 3.12's runs, and any other rule for the
reason why the run gives no results, e.g. that it has an obligation of a kind
that neither `checkableUnder` nor `isRootParameterKind` accepts; when the run gives results, it is
unchecked for `hintReason` too. -/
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
      else unchecked hintReason

/-! ## The pass -/

/-- The verdict on a program. `specs` gives the modules that PySpec specs declare, with the
names each spec declares. -/
def check (modules : Array Module) (specs : List (String × List String) := [])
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
  if !rejections.isEmpty then { rejections, unchecked := #[] } else
  -- The program passes the syntactic rules, so PyLate v0's analysis decides the violations that
  -- reject it, and the hints.
  -- PyLate v0 analyses each module alone, so it doesn't see the calls that other modules make. A
  -- module that another program module imports gets every rule that would be checked as unchecked.
  let imported : Std.HashSet String := modules.foldl (fun s m =>
    (graph.getD m.name []).foldl (fun s t => if t == m.name then s else s.insert t) s) {}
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
  | .firstWriteAfterInit => "a first write of an attribute after the object is built, through a receiver that the syntactic rules don't decide, e.g. `self`, `cls` or an alias of a class"
  | .mutationDuringIteration => "a change to the keys of a dict or set inside a loop over it that the loop then takes another step after, where CPython raises RuntimeError; a change right before a `break` keeps the rule"
  | .getitemIteration => "iteration through `__getitem__` without `__iter__`"
  | .typedDictShape => "a TypedDict operation that changes the declared shape"
  | .kindChange => "a write to a class attribute that changes its kind"

/-- Where the restriction comes from, as for `Rule.source`. -/
def AnalysisRule.source : AnalysisRule → String
  | .firstWriteAfterInit | .typedDictShape | .kindChange => "POMAD §4.9"
  | .mutationDuringIteration => "CMPR-3"
  | .getitemIteration => "POMAD §5.5"

/-! ## The restrictions that the rules enforce

docs/PyHardInputRestrictions.md is "PyHard input restrictions, v2". Its §3 gives each
restriction an ID, such as `BIND-1`. Each rule names the IDs that it enforces, and
`restrictionStatus` says how far the pass enforces each ID. -/

/-- The restriction IDs of docs/PyHardInputRestrictions.md §3 that `r` enforces. -/
def Rule.enforces : Rule → List String
  | .dynamicCode => ["CGEN-1", "CGEN-4", "REFL-2"]
  | .dynamicImport => ["CGEN-9"]
  | .threadsSignals | .finalization | .rawMemory | .moduleValue | .classNamespace
  | .importCycle | .getitemIteration | .typedDictShape | .keysBinding | .unmodelledSyntax => []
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
  | .unmodelledModule | .unmodelledMember => ["CGEN-9", "CMPR-5"]
  | .unmodelledBuiltin => ["REFL-1", "SHAPE-8"]
  | .unmodelledDunder => ["SHAPE-3", "SHAPE-4", "SHAPE-6", "REFL-2"]
  | .computedName => ["REFL-1"]
  | .computedBase => ["SHAPE-7"]
  | .userEquality => ["EQHS-1"]
  | .syntaxError => []
  | .mutationDuringIteration => ["CMPR-3"]

/-- The restriction IDs of docs/PyHardInputRestrictions.md §3 that `r` enforces. -/
def AnalysisRule.enforces : AnalysisRule → List String
  | .firstWriteAfterInit | .kindChange => ["SHAPE-1"]
  | .mutationDuringIteration => ["CMPR-3"]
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
  /-- The pass rejects every program that breaks it. -/
  | enforced
  /-- The pass rejects only some of the programs that break it. -/
  | partlyEnforced
  /-- The pass rejects more than the restriction says, e.g. the cases that a relaxation admits. -/
  | stricter
  /-- The pass admits a plain read of an imported module's name, which a program uses to read
  another module's constants and functions. -/
  | admitsPlainReads
  /-- An analysis-based rule decides it; the verdict lists the rule as unchecked when PyLate v0
  doesn't, and a later stage must check it. -/
  | checkedLater
  /-- The pass doesn't enforce it yet. -/
  | notEnforcedYet
  deriving DecidableEq, Repr

/-- The status in the docs' words. -/
def RestrictionStatus.text : RestrictionStatus → String
  | .enforced => "enforced"
  | .partlyEnforced => "partly enforced"
  | .stricter => "stricter"
  | .admitsPlainReads => "admits plain reads"
  | .checkedLater => "checked by a later stage"
  | .notEnforcedYet => "not enforced yet"

/-- How far the pass enforces restriction `id`, with a note where its parts differ; `none` for an
ID that the pass doesn't know. -/
def restrictionStatus : String → Option (RestrictionStatus × String)
  | "CGEN-1" | "CGEN-3" | "CGEN-4" | "SHAPE-5" | "SHAPE-6" => some (.enforced, "")
  | "VALS-2" => some (.enforced, "CPython 3.12's parser has no template strings, so the parser refuses every module with one")
  | "CGEN-9" => some (.stricter, "only the modules that an allowlist or a PySpec spec admits")
  | "REFL-1" => some (.stricter, "getattr, hasattr, setattr and delattr are not modelled yet, so every use is rejected")
  | "REFL-2" => some (.admitsPlainReads, "a plain read of another module's attribute is admitted: a program reads another module's constants and functions this way. `vars`, `globals`, `locals`, `__dict__`, `sys.modules` and writes to another module's attributes are rejected, so such an attribute changes only in the module that defines it")
  | "REFL-3" => some (.partlyEnforced, "only a binding of a builtin's name that a class statement can see")
  | "SHAPE-1" => some (.partlyEnforced, "an analysis-based part; a write to a class attribute is first-write-after-init's or kind-change's")
  | "SHAPE-3" => some (.enforced, "a write in a function is rejected as frozen-class-graph; any other write as an unmodelled dunder")
  | "SHAPE-4" => some (.enforced, "a definition of `__getattr__` or `__getattribute__` is rejected as an unmodelled dunder")
  | "SHAPE-7" => some (.stricter, "every base must resolve statically, so a class has one MRO")
  | "SHAPE-8" => some (.partlyEnforced, "`super` with arguments is rejected; a `super()` that isn't called at once is not yet")
  | "EQHS-1" => some (.partlyEnforced, "a dataclass that isn't frozen is not rejected yet")
  | "EQHS-2" => some (.stricter, "every use of `id` is rejected")
  | "EQHS-3" => some (.partlyEnforced, "only an `is` whose operand is a value literal; an `is` between names that hold such values is not decided")
  | "CMPR-3" => some (.partlyEnforced, "dicts and sets only, through PyLate v0's analysis")
  | "CMPR-5" => some (.stricter, "asyncio is not admitted")
  | "ANNO-1" => some (.partlyEnforced, "only typing annotations; the pass doesn't check ANNO-1's rules R1 to R7 yet")
  | _ => some (.notEnforcedYet, "")

/-- The rules that enforce restriction `id`, as backquoted IDs. -/
def enforcingRules (id : String) : List String :=
  ((Rule.all.filter (·.enforces.contains id)).map (s!"`{·.id}`") ++
    (AnalysisRule.all.filter (·.enforces.contains id)).map (s!"`{·.id}`")).eraseDups

/-- The admission pass's status for each restriction, as a markdown table for the end of
docs/PyHardInputRestrictions.md. -/
def restrictionsTable : String :=
  let rows := restrictionIds.map fun id =>
    let (status, note) := match restrictionStatus id with
      | some (st, note) => (st.text, note)
      | none => ("unknown", "")
    let rules := match enforcingRules id with | [] => "none" | rs => ", ".intercalate rs
    s!"| {id} | {status} | {rules} | {note} |"
  "\n".intercalate (["| Restriction | Status | Rules | Note |", "|---|---|---|---|"] ++ rows) ++ "\n"

/-- The rules of the admission pass, as two markdown tables for docs/PythonToDyn.md §11: the
rules that reject, and the analysis-based rules, of which the verdict lists those that only
PyLate v0 decides as unchecked. -/
def rulesTable : String :=
  let reasonText (r : Reason) := match r with | .byDesign => "by design" | .notYet => "not yet"
  let enforcesText (ids : List String) := match ids with | [] => "none" | ids => ", ".intercalate ids
  let rows := Rule.all.map fun r =>
    s!"| `{r.id}` | {r.summary} | {reasonText r.reason} | {r.decidedBy} | {enforcesText r.enforces} | {r.source} |"
  let analysis := AnalysisRule.all.map fun r =>
    let checkedBy :=
      "never checked: PyLate v0's results are hints, so the verdict always lists it as unchecked, and a later stage must check it; a violation that PyLate v0 finds for certain rejects"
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
