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
public import StrataPython.Admission.Models
public import StrataPython.Admission.ModelTableProps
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
check it: nothing proves that PyLate v0's analysis covers CPython 3.12's runs. The one exception is
`model-special-methods`, which is checked in a module that no model value may reach and that no
other program module imports.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange)
open StrataPython (stmt)

public section

/-- A module of the program: its dotted name, its statements and its source text. The rules key the
AST's nodes by their source positions, nest them by their ranges and compare positions for order,
and the pass trusts nothing about those positions: it rejects source texts whose positions the
exporter gets wrong, and checks that the ranges nest as the tree does (docs/PythonToDyn.md §6.10,
*The trees that the pass checks*). It rejects a module that comes without its text, or whose text
has a carriage return that no line feed follows, or a coding declaration of an encoding that may
decode the text otherwise than UTF-8 does (`sourceFormProblems`). Without these, the exporter's
positions are the nodes' byte offsets in the text, except after a byte order mark, which puts every
position of the first line three bytes before its text; that keeps every comparison of positions
that the rules make. It rejects a module whose statements, expressions, parameters, import aliases,
blocks of statements and `except` clauses don't nest, by their ranges, as the tree nests them, or
don't lie in their order, or whose nodes start at or after the end of the node that holds them,
beyond what CPython's parser and the verify command's call rewrite give (`nestingProblem?`). And it
rejects a module where two names, import aliases, parameters, `def` or `class` statements, lambdas
or comprehensions start at one byte, which CPython's parser never gives (`sharedStarts`). The
verdict is about these statements: that they mean what `source` means is a trusted assumption of a
caller that rewrites them, not of the pass. -/
structure Module where
  name : String
  stmts : Array (stmt SourceRange)
  /-- Whether the module is a package's `__init__`, named by the package. -/
  isPackage : Bool := false
  /-- The module's source text. The pass checks `stmts` against it (`Module`; docs/PythonToDyn.md
  §6.10), and PyLate v0 needs it for its line numbers. -/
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
  /-- An operation on an instance of a PySpec model class that the syntactic rule
  `model-special-methods` doesn't check, e.g. on a variable that holds one, `{**C()}` or
  `range(C())`. CPython performs it through special methods of the instance's type, which the
  model may not define. The rule also covers a read of an attribute through an instance of a
  model class, or through another value that the syntax doesn't resolve, e.g. `c = lib.C()` and
  then `c.Inner.nope`, since the model may not define the name. It also covers every value that
  the program gets from such an instance, or from a value that a model function gives, after the
  call that gave it, e.g. `c.xs[0]` and `c.m()` after `c = lib.C()`, or `lib.f()[0]`. From a caught
  model exception `e`, these are `e.args`, the result of `e.get()`, a field such as `e.code`, and
  `e` passed on, also when `except Exception as x` catches it. Such a value may be of a type that
  the pass doesn't follow (CGEN-10). It may also be of another type than the model declares,
  since the program may have written it, e.g. by `ys = c.xs` and `ys.append("s")`. And the rule
  covers a read of a key that may be missing from a dict whose model type is a TypedDict, e.g.
  `lib.get()["Count"]`, which may raise KeyError. It covers every operation on such a dict that
  may see a key that the TypedDict doesn't declare, whose value may be of any type, too: iteration
  over its keys or values, `items()`, `len`, `"k" in r`, and `r[k]` for a key `k` that it doesn't
  declare. -/
  | modelSpecialMethods
  /-- A call that the syntactic rule `model-callbacks` doesn't resolve to a model, e.g. a method
  call through a variable that may hold a model value, `c.on(handler)`, and a write whose receiver
  may be a model value but isn't resolved, e.g. `c.on_done = handler`: either may hand the library
  a program callable, which it may call. -/
  | modelCallbacks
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
  | .modelSpecialMethods => "model-special-methods"
  | .modelCallbacks => "model-callbacks"

/-- Every analysis-based rule. -/
def AnalysisRule.all : List AnalysisRule :=
  [.firstWriteAfterInit, .mutationDuringIteration, .getitemIteration, .typedDictShape,
   .classMemberWrite, .instanceKindChange, .nanKey, .comprehensionEffects, .computedAttributeName,
   .starredSource, .modelSpecialMethods, .modelCallbacks]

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
(`analysisVerdict`). Only `model-special-methods` and `model-callbacks` can be checked
(`analysisVerdict_checked`). -/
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
  /-- The modules of an admitted program that a model value may reach, whose whole verdict rests on
  the trusted assumptions about PySpec models (`modelTrustKinds`). -/
  modelTrusting : Array String := #[]
  /-- The PySpec model modules that the verdict was computed with, sorted: those that the pass reads
  (`readsModelOf`). The verdict holds only for their declarations. -/
  models : Array String := #[]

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
unchecked because PyLate v0 doesn't check it (`pyLateNeverChecks`). `analysisVerdict` then decides
`model-special-methods` and `model-callbacks`. -/
@[expose] def runVerdict (m : String) (run : PyLateRun) :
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

/-- Whether `analysisVerdict` decides the rule `r` by whether a model value may reach the module,
without PyLate v0's run: `model-special-methods` and `model-callbacks`. -/
@[expose] def AnalysisRule.decidedByReach (r : AnalysisRule) : Bool :=
  r == .modelSpecialMethods || r == .modelCallbacks

/-- The rejections, the unchecked rules and the checked rules of module `m`: those of PyLate v0's
run on it (`runVerdict`), with `model-special-methods` and `model-callbacks` decided without the
run (`decidedByReach`). For a module that
no model value may reach (`modelReach` is `none`), it is checked. For any other module, it is
unchecked, with `modelReach` as its reason. `check` also lists it as unchecked in a module that
another program module imports. This is sound only together with `check`, which gives
`modelReach` to every module that the program's imports connect, in either direction, to a module
that imports a model module, or, when the program uses PySpec models, to a module with code that
outside code may call with a model value (`mayGetModelValues`, `connectedTo`), or to a module with a
bare `raise` outside an `except` body, which raises again the exception that its caller handles
(`reraisesOutsideHandler`). Without PySpec models, no value is a model value. A model value reaches
a program module only through such code, or through the program modules that the imports connect it
to: through its own imports, from a module that imports it, e.g. as the argument of
`b.use(lib.C())`, or through a module that both import, e.g. a list that one module fills with model
values and another module reads. The pass
rejects every other path between program modules: a write to the builtins module or to a builtin
object, `sys.modules`, and an import by a computed name. Outside code passes the program only its
own objects, instances of the classes of the PySpec models that the pass reads, and values of
builtin classes whose use runs no outside code, and it doesn't change the program: trusted
assumptions of docs/PythonToDyn.md §6.10. -/
@[expose] def analysisVerdict (m : String) (run : PyLateRun) (modelReach : Option String) :
    Array Rejection × Array Unchecked × Array Checked :=
  let (rs, us, cs) := runVerdict m run
  if !rs.isEmpty then (rs, us, cs)
  else match modelReach with
  | some reason =>
    (rs, us.map (fun u => if u.rule.decidedByReach then { u with reason } else u), cs)
  | none => (rs, us.filter (!·.rule.decidedByReach),
    (cs.filter (!·.rule.decidedByReach)) ++
      #[{ module := m, rule := .modelSpecialMethods }, { module := m, rule := .modelCallbacks }])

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
  -- The aliases share one memo, so that each alias that their values read is followed once.
  ((typing.typeAliases mi).foldl (fun (out, kinds) (t, v) =>
    let (eval, kinds) := (annotationEvalProblems p mi.name v).run kinds
    (out ++ eval.map fun (r, why, raises, inner) =>
      let why := match inner with
        | some a => s!"the alias {a}: {why}"
        | none => why
      if raises then
        { rule := .annotations, module := mi.name, range := r
          message := s!"the type alias {t}, whose value CPython 3.12 can't evaluate: {why}" }
      else
        { rule := .unmodelledMember, module := mi.name, range := r
          message := s!"the type alias {t}, whose value is a form that the rules don't model yet: {why}" },
      kinds)) ((#[] : Array Rejection), ({} : KindMemo))).1

/-- The modules of `graph` (each with the program modules it imports) that the imports connect to a
module of `start`, following each import in both directions, and those of `start`: the import
graph's connected parts that hold a module of `start`. A value that a module of `start` holds may
reach each of them: through a module that imports it, through one that it imports, or through a
module that both import, e.g. a list that one module fills and another reads. -/
def connectedTo (graph : Std.HashMap String (List String)) (start : Std.HashSet String) :
    Std.HashSet String := Id.run do
  -- Each import, followed both ways: the modules that each module imports or is imported by.
  let neighbours : Std.HashMap String (Array String) := graph.fold (fun acc m deps =>
    deps.foldl (fun acc d => (acc.alter m (·.getD #[] |>.push d)).alter d (·.getD #[] |>.push m)) acc) {}
  -- A search from `start`: each module enters the worklist once, when it is first reached, so the
  -- steps are at most the modules that it reaches.
  let mut seen := start
  let mut work := start.toArray
  for _ in [0:start.size + neighbours.size + 1] do
    let some k := work.back? | break
    work := work.pop
    for n in neighbours.getD k #[] do
      if !seen.contains n then
        seen := seen.insert n
        work := work.push n
  -- The bound holds every step, so the worklist is empty here; were it not, every module counts.
  if !work.isEmpty then return neighbours.fold (fun s m _ => s.insert m) seen
  return seen

/-- Whether a value of an annotation may be an instance of a PySpec model class, where module `m`
evaluates the annotation at its top level. Only `None`, `bool`, a `Literal` whose values are all
`True`, `False` or `None`, and a `|` of these hold none: no class derives from `bool` or from
`None`'s class. `bool` counts only when the module doesn't bind the name, and `Literal` only when
it stands for typing's. Any other annotation may hold a model value, e.g. `object`, `int`, from
which a model class may derive, or a string. -/
def mayHoldModelValue (typing : TypingEnv) (m : String) : expr SourceRange → Bool
  | .Constant _ (.ConNone _) _ => false
  | .Name _ x _ => !(x.val == "bool" && (typing.moduleBindings m "bool").isEmpty)
  | .BinOp _ l (.BitOr _) r => mayHoldModelValue typing m l || mayHoldModelValue typing m r
  | .Subscript _ v i _ =>
    let args := match i with
      | .Tuple _ es _ => es.val
      | e => #[e]
    !(typing.memberOf m #[] v == some "Literal" && !args.isEmpty && args.all fun
        | .Constant _ (.ConTrue _) _ | .Constant _ (.ConFalse _) _ | .Constant _ (.ConNone _) _ => true
        | _ => false)
  | _ => true

/-- Whether outside code may call code of module `m`, of statements `stmts` and nodes `ns`, with a
model value. Such code is a function that the module defines at its top level with a parameter that
may hold a model value (`mayHoldModelValue`), any other function or `lambda` of the module with a
parameter, at any depth and methods included, or a class with a base or a decorator, whose call may
take arguments that no `def` of the program declares, e.g. those of `Exception` or of a dataclass's
`__init__`. A parameter without an annotation, such as a method's `self`, and a `*args` or
`**kwargs` parameter may hold one. A top-level function whose parameters hold no model value is a
root function, which outside code calls only with values of its annotated types (docs/PythonToDyn.md
§6.10). Any other function counts whenever it has a parameter, so this doesn't rest on the trust
that outside code calls only root functions. -/
def mayGetModelValues (typing : TypingEnv) (m : String) (stmts : Array (stmt SourceRange))
    (ns : Array Node) : Bool :=
  let topLevel : Std.HashSet (Nat × Nat) := stmts.foldl (fun s st => match st with
    | .FunctionDef r .. | .AsyncFunctionDef r .. => s.insert (r.start.byteIdx, r.stop.byteIdx)
    | _ => s) {}
  -- Whether a call may pass a value: any parameter, also `*args` or `**kwargs`.
  let takes : arguments SourceRange → Bool
    | .mk_arguments _ posonly pos vararg kwonly _ kwarg _ =>
      vararg.val.isSome || kwarg.val.isSome || !(posonly.val ++ pos.val ++ kwonly.val).isEmpty
  -- Whether a call of a top-level function may pass a model value, by its annotations.
  let mayGet : arguments SourceRange → Bool
    | .mk_arguments _ posonly pos vararg kwonly _ kwarg _ =>
      vararg.val.isSome || kwarg.val.isSome ||
        (posonly.val ++ pos.val ++ kwonly.val).any fun
          | .mk_arg _ _ t _ => t.val.all (mayHoldModelValue typing m)
  ns.any fun
    | .stmt (.FunctionDef r _ args ..) | .stmt (.AsyncFunctionDef r _ args ..) =>
      if topLevel.contains (r.start.byteIdx, r.stop.byteIdx) then mayGet args else takes args
    | .expr (.Lambda _ args _) => takes args
    | .stmt (.ClassDef _ _ bases _ _ decos _) => !bases.val.isEmpty || !decos.val.isEmpty
    | _ => false

/-- Whether module `ns` has a bare `raise` outside an `except` body of its own scope: at the
module's top level, in a `finally` body, or in a function or class body whose `raise` no `except`
body inside it encloses. CPython then raises again the exception that it handles when it runs the
`raise`, which may be one that outside code caught, e.g. a `lib.Err` that outside code caught
before it called the function or imported the module. -/
def reraisesOutsideHandler (ns : Array Node) : Bool := Id.run do
  let raises := ns.filterMap fun
    | .stmt (.Raise r ⟨_, none⟩ _) => some r.start.byteIdx
    | _ => none
  if raises.isEmpty then return false
  -- Each `except` body (`some true`), function and class (`some false`) and bare `raise`
  -- (`none`), by its range. The ranges nest or are disjoint, so in the order of their starts,
  -- outer ones first, a stack holds the bodies around each `raise`.
  let scopes := ns.flatMap fun
    | .stmt (.Try _ _ hs _ _) | .stmt (.TryStar _ _ hs _ _) => hs.val.map fun
      | .ExceptHandler r _ _ _ => (r.start.byteIdx, r.stop.byteIdx, some true)
    | .stmt s@(.FunctionDef ..) | .stmt s@(.AsyncFunctionDef ..) | .stmt s@(.ClassDef ..) =>
      #[(s.ann.start.byteIdx, s.ann.stop.byteIdx, some false)]
    | _ => #[]
  let events := sortArray (scopes ++ raises.map fun p => (p, p, none)) fun a b =>
    a.1 < b.1 || (a.1 == b.1 && a.2.1 > b.2.1)
  let mut stack : Array (Nat × Bool) := #[]
  for (start, stop, kind) in events do
    -- Close the bodies that end before this one starts; each pop removes one.
    for _ in [0:stack.size] do
      if stack.back?.any (·.1 ≤ start) then stack := stack.pop else break
    match kind with
    | some handler => stack := stack.push (stop, handler)
    | none => if !(stack.back?.any (·.2)) then return true
  return false

/-- The kinds of the trusted assumptions about PySpec models, each with what it trusts, in the
words of items 5 and 8 to 10 of docs/PythonToDyn.md §6.10's list of trusted assumptions. The whole
verdict on a module that a model value may reach rests on them, and no later stage checks them, so
`py.admission` lists them as `trustingModels` for such a module. -/
def modelTrustKinds : List (String × String) :=
  [("library-runs-no-program-code", "a library that the program calls runs no program code (docs/PythonToDyn.md §12.9, The library runs no program code). The rule model-callbacks checks that the library gets no callable from the program; this trusts the other half: the library runs no program code through an object that it receives or holds, neither a method of the object's class nor a callable stored in the object"),
   ("faithful-models", "a PySpec model describes its library faithfully, as docs/PythonToDyn.md §11 details: its modules' names, its classes' members, MROs and metaclasses, and the library's subclasses that it doesn't declare. The MRO that it gives a model class, restricted to the classes that it names, is the library's MRO restricted to the same classes. No value that the library returns, raises, or stores in an object that it hands out reaches a module object through any chain of attribute reads, items or iteration, including an exception's __context__ and __cause__"),
   ("library-finalizers", "a library class's finalizer has no effect that the program can observe"),
   ("model-element-types", "docs/PythonToDyn.md §12.9's Model values and Model returns. Each part that the library made of a value that a model function or method returns, or that a model field holds, at any depth, has the type declared at its position, by isinstance, with the return test's promotions, e.g. an int where a float is declared, except where the type is Any, a type variable or a lazy type. A part that the program wrote keeps the type that the program gave it. A part that is an instance of a library subclass of its declared builtin type T overrides none of the members and special methods that the admission rules admit on T")]

/-- The names that each module of the PySpec model table `t` declares, other than ghosts. -/
def specNames (t : Model.Table) : List (String × List String) :=
  -- A ghost is not a member of the library.
  t.modules.toList.map fun (m, names) => (m, names.toList.filterMap fun
    | (_, .ghost _) => none
    | (n, _) => some n)

/-- A model class's base as `specExceptionClasses` names it: a builtin by its name, any other
class by its full name. -/
def specBaseText (b : PythonIdent) : String :=
  if toString b.pythonModule == "builtins" then b.name else toString b

/-- The top-level classes of the PySpec model table `t`, as the module, the class and the names
of its bases. -/
def specClassList (t : Model.Table) : List (String × String × List String) :=
  t.modules.toList.flatMap fun (m, names) => names.toList.filterMap fun
    | (n, .cls c) => if c.path.size == 1 then some (m, n, c.decl.bases.toList.map specBaseText) else none
    | _ => none

/-- The builtin type of a PySpec type that is one type, by its key in `cpythonInventory`: a builtin
class, e.g. `str`, also with type arguments, e.g. `list[int]` as `list`, or `None` as `NoneType`. -/
def specBuiltinType (ty : Specs.SpecType) : Option String :=
  if !ty.intLits.isEmpty || !ty.stringLits.isEmpty || !ty.typedDicts.isEmpty then none
  else match ty.idents.toList with
    | [si] =>
      if toString si.name == "_types.NoneType" then some "NoneType"
      else if toString si.name.pythonModule == "builtins" && inventoryTypes.contains si.name.name then
        some si.name.name
      else none
    | _ => none

/-- The builtin types that a call of the model function `k` may give, if every declaration of it
returns the same builtin type (`specBuiltinType`): that type, with the promotions of the trusted
assumption `model-element-types`, by which a `float` may be an `int`, a `complex` a
`float` or an `int`, and a `bytes` a `bytearray` or a `memoryview`. An `int` may be a `bool`, its
subclass. -/
def modelBuiltinTypes (ms : Models) (k : FuncKey) : Option (List String) :=
  let promoted : String → List String
    | "int" => ["int", "bool"]
    | "float" => ["float", "int", "bool"]
    | "complex" => ["complex", "float", "int", "bool"]
    | "bytes" => ["bytes", "bytearray", "memoryview"]
    | t => [t]
  match ((ms.funcs.get? k).getD #[]).toList.map (specBuiltinType ·.returnType) with
  | t :: rest => if t.isSome && rest.all (· == t) then t.map promoted else none
  | [] => none

/-- The builtin types that a call of the model function `k` may give. A call of a callable of the
list of stdlib members (`stdlibCallables`), e.g. `json.loads`, gives its entry's results, whatever
a model of the module declares: the pass knows what CPython's callable gives, e.g. a list from
`json.loads("[1]")`. A call of any other function gives what `modelBuiltinTypes` says. -/
def callTypes (ms : Models) (k : FuncKey) : Option (List String) :=
  match k.path.isEmpty, stdlibCallableByKey[(k.module, k.name)]? with
  | true, some e => some e.results
  | _, _ => modelBuiltinTypes ms k

/-- Whether the PySpec type `ty` mentions `bytes`, also as a type argument or in a TypedDict. -/
def specMentionsBytes (ty : Specs.SpecType) : Bool :=
  ty.idents.attach.any (fun ⟨si, _⟩ => toString si.name == "builtins.bytes" ||
    si.args.attach.any fun ⟨a, _⟩ => specMentionsBytes a) ||
  ty.typedDicts.attach.any fun ⟨td, _⟩ => td.fieldTypes.attach.any fun ⟨t, _⟩ => specMentionsBytes t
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

/-- The names that the classes of the PySpec model table `t` declare, nested classes' included:
their fields, class variables, nested classes and methods. -/
def modelMemberNames (t : Model.Table) : List String :=
  let declared (d : Specs.ClassDef) : List String :=
    (d.fields.map (·.name) ++ d.classVars.map (·.name) ++ d.subclasses.map (·.name) ++
      d.methods.map (·.name)).toList
  (t.modules.toList.flatMap fun (_, es) => es.toList.flatMap fun
    | (_, .cls c) => declared c.decl
    | _ => []) ++ t.nested.toList.flatMap fun (_, c) => declared c.decl

/-- Whether a model declares `bytes`, in a function's or a method's parameters or return type, in
a class's field, or in a type alias: a value that the model declares `bytes` may then be a
`bytearray` or a `memoryview` (`conditionalTypes`). -/
def modelsMentionBytes (ms : Models) : Bool :=
  let fn (d : Specs.FunctionDecl) : Bool :=
    specMentionsBytes d.returnType || (d.args.args ++ d.args.kwonly).any (specMentionsBytes ·.type)
  ms.funcs.fold (fun b _ ds => b || ds.any fn) false ||
    ms.decls.fold (fun b _ d => b || d.fields.any (specMentionsBytes ·.type)) false ||
    ms.table.modules.any fun (_, es) => es.any fun
      | (_, .alias d) => specMentionsBytes d
      | _ => false

/-- The verdict on a program, given the PySpec models of the modules outside the program that it
may import. -/
def check (modules : Array Module) (specInputs : Array Model.ModelInput := #[])
    (keepStates : Bool := false) : Verdict :=
  -- Before the model table that every rule reads is built, the model of a CPython module without
  -- a list of admitted members is dropped (`readsModelOf`), and one with a list
  -- (`stdlibSpecMembers?`) keeps only the declarations of those members.
  let specInputs := (specInputs.filter (readsModelOf <| toString ·.module)).map fun mi =>
    match stdlibSpecMembers? (toString mi.module) with
    | some keep => { mi with sigs := mi.sigs.filter fun
        | .classDef d => keep.contains d.name
        | .functionDecl f => keep.contains f.name
        | .typeDef d => keep.contains d.name
        | .externTypeDecl n _ => keep.contains n
        | .ghostDecl _ => true }
    | none => mi
  match Model.buildTable specInputs with
  | .error errs =>
    { rejections := errs.map fun e =>
        { rule := .modelNames, module := e.module, range := e.loc,
          message := s!"the PySpec models can't be read: {e.message}" }
      unchecked := #[] }
  | .ok table =>
  let models := Models.ofTable table
  let specs := specNames table
  let specClasses := specClassList table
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
  let (modelAliases, modelValues) := modelMemberKinds table
  let p := programInfo infos specMembers specExceptions (modelClassTable table models.openness)
    (table.modules.foldl (·.insert ·.1) {}) (specs := specs) (modelAliases := modelAliases)
    (modelValues := modelValues)
  let typing := typingEnv p
  -- The names that a model imports, through any chain of model imports, from a member that the
  -- by-design rules deny: a reference to one gets that member's rule.
  let modelImportDenials : Std.HashMap (String × String) (Rule × String) :=
    table.modules.foldl (fun acc (m, es) => es.foldl (fun acc (n, e) => match e with
      | .imported src =>
        match (table.importChain src (table.modules.size + 1)).findSome? fun id =>
            (memberByDesign (toString id.pythonModule) id.name).map (·, toString id) with
        | some d => acc.insert (m, n) d
        | none => acc
      | _ => acc) acc) {}
  -- What the program's module-level names stand for, as the PySpec models see them, once.
  let modelRefs := modelNames p models modelImportDenials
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
  let members := memberFacts p infos importErrors (modelsMentionBytes models) (modelMemberNames table)
  -- The modules that import a model module, and those that the program's imports connect to one
  -- of them, in either direction: a model value may reach them.
  let modelModules : Std.HashSet String := table.modules.foldl (·.insert ·.1) {}
  let direct : Std.HashSet String := walked.foldl (fun s (m, ns) =>
    if (importsOf modelModules m ns).isEmpty then s else s.insert m.name) {}
  let modelsReach := connectedTo graph direct
  -- The modules that the program's imports connect to a module with code that outside code may
  -- call with a model value, also when no program module imports a model module. Without PySpec
  -- models, no value is a model value.
  let callsReach : Std.HashSet String := if table.modules.isEmpty then {} else
    connectedTo graph (walked.foldl (fun s (m, ns) =>
      if mayGetModelValues typing m.name m.stmts ns || reraisesOutsideHandler ns then s.insert m.name
      else s) {})
  let modelReach (m : String) : Option String :=
    if modelsReach.contains m then
      some "the program's imports connect the module to a module that imports a PySpec model module, so a model value may reach it"
    else if callsReach.contains m then
      some "the module, or a module that the program's imports connect it to, has code that outside code may call with a model value, or a bare raise outside an except body, which raises again the exception that its caller handles"
    else none
  -- A model class whose instances may read a class variable that the by-design rules deny, or
  -- whose MRO the pass can't compute (`classDenials`), may hand the program an instance without
  -- its class being named, e.g. to
  -- `except Exception as e`, through a base class, or to a root function's parameter. So while the
  -- models have such a class, every module that a model value may reach is rejected, at its first
  -- import of a model module if it has one.
  let denial := (modelRefs.classDenials.toList.mergeSort fun a b =>
    s!"{a.1.1}.{qualName a.1}" ≤ s!"{b.1.1}.{qualName b.1}").head?
  let denials : Array Rejection := match denial with
    | none => #[]
    | some ((cm, cp), rule, why) => walked.filterMap fun (m, ns) =>
      (modelReach m.name).map fun reach =>
        let first := (m.stmts[0]?.map (·.ann)).getD SourceRange.none
        let r := (ns.findSome? fun
          | .stmt s@(.Import ..) | .stmt s@(.ImportFrom ..) =>
            if (importsOf modelModules m #[.stmt s]).isEmpty then none else some s.ann
          | _ => none).getD first
        { rule, module := m.name, range := r,
          message := s!"the PySpec model class {cm}.{qualName (cm, cp)}, {why}: an instance may reach the module without its class named, e.g. in except Exception as e, since {reach}" }
  let perModule := compileErrors ++ shadowing ++ submoduleNames ++ (walked.zip infos).flatMap fun ((m, ns), mi) =>
    let c := nameContext m.name (specs ++ ownOnce) m.stmts ns p.imports modelImportDenials
      ((typing.typeAliases mi).map (·.2.ann)) (imported.contains m.name) mi.scopes
    -- The builtin types that a model function's call may give (`callTypes`).
    let tied := tiedNames models mi
    let modelType (l : Locals) : expr SourceRange → Option (List String)
      | .Call _ f _ _ => match modelRef p models modelRefs.imports modelRefs.roots tied m.name l f with
        | some (.func k) => callTypes models k
        | _ => none
      | _ => none
    -- Whether the model rules resolve `e`, and so decide what a read on it gives: anything but a
    -- value that a model gives whose kind they don't know.
    let modelDecided (l : Locals) (e : expr SourceRange) : Bool :=
      match modelRef p models modelRefs.imports modelRefs.roots tied m.name l e with
      | some .other | none => false
      | some _ => true
    checkNamesWith c m.stmts ns ++
      checkMembers p c mi { members with modelValue := (modelReach m.name).isSome } modelType
        modelDecided ++
      checkRestrictions p c m.stmts ns ++ checkSyntax m.name m.stmts ++
      checkAnnotationNames p m.name m.stmts ns mi.scopes ++ checkDefaultSpecs p m.name ns ++ checkAssignedSpecs p m.name ns ++ checkTypedDictPrivateItems p m.name ns ++ checkDefaults m.name m.stmts ns ++ checkShapes p mi ++ checkClasses p mi ++
      checkRebinding mi ++ checkTypingValues typing mi ++ checkTypeAliasValues p typing mi ++ checkModels p models modelRefs c mi (reachable := (modelReach m.name).isSome) ++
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
  let rejections := ((perModule ++ denials).toList.mergeSort fun a b =>
    a.module < b.module || (a.module == b.module && a.range.start.byteIdx ≤ b.range.start.byteIdx)).toArray
  if !rejections.isEmpty then { rejections, unchecked := #[] } else
  -- The program passes the syntactic rules, so PyLate v0's analysis decides the violations that
  -- reject it, and the hints.
  -- PyLate v0 analyses each module alone, so it doesn't see the calls that other modules make. A
  -- module that another program module imports gets every rule that would be checked as unchecked.
  let runs := modules.map fun m => runPyLate m.source m.stmts keepStates
  -- The model modules, for `py.admission`: the verdict holds only for them.
  let models : Array String := (table.modules.toList.map (·.1)).mergeSort (· ≤ ·) |>.toArray
  -- The modules whose verdict rests on the trusted assumptions about PySpec models: those that a
  -- model value may reach.
  let trusting (m : String) : Bool := (modelReach m).isSome
  let results := (modules.zip runs).map fun (m, run) =>
    let (rs, us, cs) := analysisVerdict m.name run (modelReach m.name)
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
        (cs.map (·.rule.id)) (us.map fun u => (u.rule.id, u.reason))
        (trustingModels := if trusting m.name then modelTrustKinds.map (·.1) else [])
        (modelValues := us.any (·.rule == .modelSpecialMethods)) (models := models.toList))
    { rejections := #[], unchecked := results.flatMap (·.2.1), checked := results.flatMap (·.2.2),
      facts, modelTrusting := (modules.filter (trusting ·.name)).map (·.name), models }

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
  | .modelSpecialMethods => "every operation on an instance of a PySpec model class that the syntactic rule `model-special-methods` doesn't check, e.g. on a variable that holds one, `{**C()}` or `range(C())`; and a read of an attribute through an instance of a model class or another value that the syntax doesn't resolve, e.g. `c.Inner.nope` after `c = lib.C()`; and every value that the program gets from such an instance, or from a value that a model function gives, after the call that gave it, e.g. `c.xs[0]` after `c = lib.C()`, also after a write through an alias such as `ys = c.xs` and `ys.append(\"s\")`, and, for a model exception `e` that a handler catches, also as `except Exception as x`, `e.args`, `e.get()`, a field such as `e.code`, and `e` passed on; and a read of a key that may be missing from a dict whose model type is a TypedDict, e.g. `lib.get()[\"Count\"]`, and every operation on such a dict that may see a key that the TypedDict doesn't declare, e.g. iteration over its keys or values, `items()`, `len`, `\"k\" in r`, and `r[k]` for a key `k` that it doesn't declare"
  | .modelCallbacks => "a call that the syntactic rule `model-callbacks` doesn't resolve to a model, e.g. a method call through a variable that may hold a model value, `c.on(handler)`, and a write whose receiver may be a model value but isn't resolved, e.g. `c.on_done = handler`, which may hand the library a program callable"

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
  | .modelSpecialMethods | .modelCallbacks => "docs/PythonToDyn.md §11, The admission rule for PySpec models"

/-! ## The restrictions that the rules enforce

docs/PyHardInputRestrictions.md is "PyHard input restrictions, v2". Its §3 gives each
restriction an ID, such as `BIND-1`. Each rule names the IDs that it enforces, and
`restrictionStatus` says how far the pass enforces each ID. -/

/-- The restriction IDs of docs/PyHardInputRestrictions.md §3 that `r` enforces. -/
def Rule.enforces : Rule → List String
  | .dynamicCode => ["CGEN-1", "CGEN-4", "REFL-2"]
  | .dynamicImport => ["CGEN-9"]
  | .threadsSignals | .finalization | .rawMemory | .moduleValue | .classNamespace | .defaultAnnotation | .typingNameBinding
  | .importCycle | .exceptClause | .getitemIteration | .typedDictShape | .classCreation | .keysBinding
  | .modelNames | .modelSpecialMethods => []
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
  | .stubContract | .stubForwardReference | .modelContract | .modelCallbacks => ["CGEN-10"]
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
  | .modelSpecialMethods | .modelCallbacks => ["CGEN-10"]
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
  | "REFL-1" => some (.syntacticallyEnforced, "a literal name is checked as the access that the call makes: `getattr(o, \"a\")` and `hasattr(o, \"a\")` as the read `o.a`, and `setattr(o, \"a\", v)` as the write `o.a = v`, so the rules for `o.a` apply, except that a module as `o` is a module used as a value (`module-value`), e.g. `getattr(lib, \"sub\")`. The pass is stricter on two kinds of literal names, which it rejects: one that attribute syntax can't spell, e.g. `\"a-b\"`, and a private name `\"__x\"` inside a class, which CPython doesn't rename. `delattr` is rejected as not yet, since the Python semantics has no body for it, and with any name, as `del o.a` is. A computed name is the analysis-based rule computed-attribute-name, which PyLate v0 never checks, and a `setattr` with one in a method makes its class open for CGEN-10. The other three builtins are admitted only as callees. Stricter than the row: in a program that writes or reads an attribute by a computed name, a plain read and a `getattr(o, \"n\")` of a literal name that no type and no program class has are rejected, since its AttributeError, which PyLate v0 models, may not happen there")
  | "REFL-2" => some (.looserAndStricter, "the pass is looser on one form: a plain read of another module's attribute, e.g. `m.x`, is admitted: a program reads another module's constants and functions this way. It is stricter on dunders: the admitted dunder attributes and methods are those of PyLate v0's dispatch list, so e.g. `__length_hint__` and `__post_init__` are rejected, and `__init_subclass__` and `__set_name__` are rejected for soundness (SHAPE-6). `vars`, `globals`, `locals`, `__dict__`, `sys.modules` and writes to another module's attributes are rejected, except through an attribute name that the program computes, e.g. `getattr(o, n)`, which `computed-attribute-name` covers and nothing checks yet. Stricter than the row on members: a read of a builtin method or data attribute is admitted only if the list of builtins (`Admission/Builtins.lean`) holds it at every owner that the receiver may have, e.g. `x.hex()` on a value whose type the syntax doesn't show is rejected, since it may read `float.hex`; `K.mro`, a read `K.n` that no class of `K`'s MRO binds, an attribute of a program function, and a call of a builtin data attribute, e.g. `(1).real()`, are rejected; and a builtin, or a member of `sys` or `json`, whose admitted forms are only some of CPython's, e.g. `min`, `iter` or `json.loads`, is rejected other than as a callee")
  | "SHAPE-6" => some (.stricter, "the admitted dunder methods are those of PyLate v0's dispatch list, so the in-place operator methods are rejected, and so are the other dunders outside it, e.g. `__length_hint__` or `__post_init__`. Most of them are rejected only because PyLate v0 doesn't model them. `__init_subclass__` and `__set_name__` are rejected for soundness: CPython runs them inside `type.__new__`, after it fills the new class's `__class__` cell, but the translator fills the cell only after `__build_class__` returns (docs/PythonToDyn.md §6.7), so a method of the new class that they call may fail in the IR where CPython succeeds. Currently `class-body` and `function-decorator` also reject every way to reach `__set_name__`. A dunder method may still be set through an attribute name that the program computes, e.g. `setattr(C, n, f)`, which `computed-attribute-name` covers and nothing checks yet. A dunder read on a builtin value, function or class that the syntax shows, e.g. `[].__len__()`, `str.__len__(s)` or `iter.__call__`, is rejected too. So is one on a program class or an instance of one that no class body of its MRO binds before a class outside the program, e.g. `D.__len__` for `class D(list)` or a dataclass's generated `__init__`, and one on a value whose type the syntax doesn't show, e.g. `x.__len__()` on a parameter, also `self.__len__()` on a method's first parameter, which a call through the class may pass any value, other than on `super()` in a method")
  | "CGEN-10" => some (.syntacticallyEnforced, "the syntactic part is enforced: a value that the program gets from a stub or from the PySpec models has a closed type, i.e. everything that it can hold, through fields, method returns, class variables, nested classes and subclasses, has a type that the rules follow to its end, with no `Any`, `object`, lazy type such as an iterator, generic without type arguments, TypedDict, missing annotation, field without an annotation, or name that they don't follow. For a value that a PySpec model gives, the element types count as declared, by the trusted assumption `model-element-types` of docs/PythonToDyn.md §6.10: when a model function or method returns a value, or the library stores one in a model field, each part that the library made, at any depth, is at that moment an instance of the type declared at its position (by `isinstance`, so subclasses are allowed, but a library subclass of a builtin type overrides none of the members that the rules admit on it), with the return test's promotions: a `float` may be an `int`, a `complex` a `float` or an `int`, a `bytes` a `bytearray` or a `memoryview`, and a `Literal` any value of its class, except where the type is `Any`, a type variable or a lazy type; a part that the program wrote keeps the type that the program gave it. A TypedDict in a PySpec model is the exception to the rule about TypedDicts: it is closed in its declared keys when the types of their values are closed, by the same assumption, which says that it has every required key, that each declared key's value has its declared type, and that keys that it doesn't declare may be present, with values of any type. Every TypedDict in a program's stub stays open. stub-contract checks the program's stubs, and model-contract checks each call of a model function, method or class and each read of a declared field of a caught model exception, so `lib.A()` is rejected exactly when `def f() -> lib.A: ...` is. A stub's write footprint is not the pass's: POMAD v2 havocs what the arguments reach. A later stage checks the rest. The rules see only the fields that a program class's methods write, so first-write-after-init checks the other writes, in every module. The analysis-based rule model-special-methods covers a read of a name that a model class doesn't declare but another type or class has, e.g. `f().split`, which `str` has (a read of a name that no type and no class has, e.g. `f().conn`, is rejected: unmodelled-member), every later read of what a model value holds, e.g. `c.xs[0]`, an operation on a model TypedDict that may see a key that it doesn't declare, and the other values of a caught model exception, e.g. `e.args`, a field such as `e.code`, a method's result such as `e.get()`, and `e` passed on, also when `except Exception as x` catches it; nothing checks it yet, so a later stage must")
  | "SHAPE-1" => some (.syntacticallyEnforced, "the syntactic rules decide writes through a name that resolves to a class or a module; first-write-after-init, class-member-write and instance-kind-change decide the others")
  | "SHAPE-7" => some (.enforced, "a base may stand for several classes: `X if c else Y`, or a name that each branch of one `if` statement at the module's top level binds, and every rule holds in each world. A class with more than 4 possible MROs, a base that the syntax can't enumerate, e.g. `class C(make())` or `class C(*bs)`, a PySpec model class as a base, alone or among several, a base whose layout and class creation the rules don't model, e.g. `int`, `bool` or `enum.Enum`, and a subscripted base other than `dict[…]`, `list[…]` or `set[…]`, or `List[T]`, `Set[T]` or `Dict[K, V]` whose arguments are builtin names other than those that start with `_`, `None`, program classes, and subscripted `list`, `dict`, `set`, `frozenset`, `tuple` or `type` (such as `type[int]`), are rejected (`computed-base`), e.g. `P[int]`, `B[str]` after `B = List[int]`, `Dict[int]` or `tuple[int]`, and so is a world in which CPython 3.12 fails to create the class (`class-creation`). The rules model the layouts of `object`, the builtin exceptions, `FrozenInstanceError`, the builtin collections such as `list` and `str`, their typing aliases such as `List[int]`, whose `__mro_entries__` adds `Generic`, `TypedDict`, and the program's classes, `__slots__` included, and the checks that `@dataclass` makes when it creates the class. So they decide the creation of every class of an admitted program, with one gap. A read of a name that nothing has bound yet when the class statement runs, e.g. `class C(P)` before `class P`, where CPython raises NameError, is not covered yet")
  | "EQHS-2" => some (.enforced, "by the trusted assumption *`id`* of docs/PythonToDyn.md §6.10: no later stage decides `id(a) == id(b)` from object identity or lifetimes")
  | "CMPR-4" => some (.stricter, "a lazy builtin as the argument of another one, e.g. `enumerate(zip(xs, ys))`, is rejected: its consumer is then neither a `for` nor an eager builtin. A generator expression is admitted only as the sole argument of an eager builtin, so `sum((x for x in xs), 0)` and `sorted((x for x in xs), reverse=True)` are rejected. The `join` of a separator that isn't a string literal, e.g. `sep.join(map(str, xs))`, counts as no eager builtin, so a generator expression or a lazy builtin as its argument is rejected. A call of an eager builtin must also bind one of the forms that the list of builtins gives it, so e.g. `min(xs, default=0)` and `sorted(xs, key)` are rejected")
  | "EQHS-4" => some (.checkedLater, "")
  | "CMPR-2" => some (.checkedLater, "the walrus part is enforced: BIND-2 rejects every assignment expression")
  | "CMPR-3" => some (.checkedLater, "no syntactic rule decides it: PyLate v0 rejects a change to a dict or set when it finds that the loop certainly takes another step after it, and leaves the rest to a later stage; a change right before a `break`, where CPython raises nothing, keeps the rule; comprehension-effects, which nothing checks yet, decides a change to a comprehension's source")
  | "VALS-1" => some (.partlyEnforced, "a class body that is only `...`, e.g. `class E(Exception): ...`, is admitted: it does what `pass` does")
  | "CMPR-5" => some (.stricter, "the `asyncio` package is rejected as not yet (`coroutine`), also with a model, until an analysis decides the restriction's condition")
  | "UNPK-1" => some (.syntacticallyEnforced, "a starred target is admitted; whether its source is a builtin container is the analysis-based rule starred-source, which PyLate v0 never checks")
  | "ANNO-1" => some (.partlyEnforced, "every annotation must be a type expression whose names stand for types that the rules model. This holds also inside a function body and in a string, which CPython 3.12 doesn't evaluate. Every name that an annotation reads must be bound once, outside compound statements. If CPython 3.12 evaluates the annotation, the name must be bound before it. A name must stand for a class, an admitted typing member or an alias of one, not for a value, a function or a module. Every member of another program module that it reads must be bound once at that module's top level, outside compound statements. String annotations are checked in signatures, class bodies and function bodies alike. The values of `Literal[...]` and `Annotated`'s metadata aren't read as forward references. A parameter's constant default and an annotated assignment's constant value must be values of the annotation read as a spec. The pass doesn't check ANNO-1's rules R1 to R7 yet")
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
    let checkedBy := if r.decidedByReach
      then "nothing yet: a module that the program's imports connect, in either direction, to a module that imports a PySpec model module, or, when the program uses PySpec models, to a module with code that outside code may call with a model value, or to a module with a bare `raise` outside an `except` body, lists it as unchecked, since a model value may reach it, and so does a module that another program module imports; a later stage must check it there. Any other module gets it as checked: no model value reaches it"
      else if (pyLateNeverChecks r).isSome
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
