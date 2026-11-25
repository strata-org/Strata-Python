/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Runtime
public import StrataPython.Admission
public import StrataPython.Admission.AwsScript
public import StrataPython.Dyn.PySpec.Resolve

set_option autoImplicit false

/-!
# Rule U: the analysis-based rules of admission that a run's evidence clears

Admission's verdict leaves some analysis-based rules unchecked for the script (`Verdict.unchecked`),
e.g. `nan-key`: nothing checked that no float NaN becomes a dict key. A "proved" needs each of them
cleared. An entry (`Entry`) clears one rule for the module `__main__` from the run's evidence
(`Evidence`), built once per run:
- `aws`: the result of the rule set for scripts that call AWS through `call_boto3`
  (`Admission/AwsScript.lean`) on the admitted tree, when the manifest names the rule set; every
  entry needs it to have run and passed, because its facts (a module body of only imports, defs
  and the call `main()`, and only str constants as attribute names), with admission's rules
  `nested-class` and `global-nonlocal` (no class inside a function, no `global` or `nonlocal`), are
  what make the syntactic tests below enough;
- `walk`: the `ScriptFacts` of one walk over every node of the admitted tree (`scriptFacts`);
- `models`: the facts of the PySpec signatures of the model modules (`modelFacts`);
- `premises`: the runtime's premises that the manifest maps by role (`mappedPremises`);
- `lowering`: the lowering's statement that it checks that each source of a comprehension or of one
  of its `for` clauses is a list, and the exact types of the values that an operation reads or works
  on, of every key, value and element at any depth of what an operation compares, tests or hashes,
  of every stored key that a dict lookup compares, and of every hashed value, and that no value that
  the lowered program reads is a float (`loweringChecksTags`, false in this build);
- `compEffects`: the count of comprehension operations that the comprehension-effects check of the
  inlined module cleared, when it ran and passed.

An entry gives a `Clearance`, which holds the entry's rule and the evidence values it read, or
nothing; the report reads nothing from it. `uncoveredRules` keeps every unchecked rule that no entry
clears, by module and rule, never by admission's reason, so a rule without an entry, or one that
admission adds later, stops a "proved".
-/

namespace StrataPython.Dyn.Verify.RuleU

open StrataDDM (SourceRange)
open Strata.Dyn.Verify
open StrataPython (stmt expr)
open StrataPython.AstWalk (Node argumentsIdentifiers typeParamsIdentifiers)
open StrataPython.Admission (AnalysisRule)
open StrataPython.Admission.AwsScript (splitIdentifiers)

public section

@[expose] section

/-! ## The walk -/

/-- The identifiers that write, delete or reach an attribute or a namespace by a route that the
syntax doesn't show as an attribute write. `getattr` and `hasattr` are among them, because
`getattr(o, "__setattr__")` holds `__setattr__` only as a string. -/
def reflectiveNames : List String :=
  ["getattr", "hasattr", "setattr", "delattr", "vars", "__setattr__", "__delattr__", "__dict__",
   "__class__"]

/-- The methods that change no dict, set or list. -/
def readMethods : List String := ["get"]

/-- The identifiers of the builtins that build a set or a dict from elements that no operand test
sees, e.g. `set([v, float("nan")])`. -/
def setBuilderNames : List String := ["set", "frozenset", "dict", "fromkeys"]

/-- What one walk over the admitted tree finds. Each `Bool` other than `methodArgs` and `callees`
says whether the tree holds such a construct; those two say whether every call has the form that
they allow. -/
structure ScriptFacts where
  /-- An attribute that is written or deleted (by any target: assignment, augmented and annotated
  assignment, `for`, `with`, comprehension, `del`), or an identifier of `reflectiveNames`. -/
  attrWrites : Bool
  /-- A subscript that is written or deleted, an augmented assignment, a `del`, a method call whose
  name isn't in `readMethods`, an attribute anywhere other than as the callee of a call of a
  method of `readMethods` (so `pop = d.pop` counts), or the identifier `getattr`. -/
  keyChanges : Bool
  /-- Every method call is a call of a method of `readMethods` with one or two positional
  arguments and no keyword: a str constant, then a constant or an empty list, dict or tuple. -/
  methodArgs : Bool
  /-- Every call's callee is a method call that `methodArgs` allows, or a name that the script
  binds nowhere other than by a module-level `def` or import, so a module-level def, a
  module-level import or a builtin; and the script has no `import *`. -/
  callees : Bool
  /-- A starred target, as in `a, *b = xs`. -/
  starredTargets : Bool
  /-- A class statement. -/
  classDefs : Bool
  /-- A set display, a set comprehension, or an identifier of `setBuilderNames`. -/
  setBuilders : Bool
  /-- An `except ... as` name. -/
  exceptNames : Bool
  /-- The number of list, set and dict comprehensions, at any depth. -/
  comprehensions : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The facts of a tree without nodes. -/
def ScriptFacts.empty : ScriptFacts :=
  { attrWrites := false, keyChanges := false, methodArgs := true, callees := true,
    starredTargets := false, classDefs := false, setBuilders := false, exceptNames := false,
    comprehensions := 0 }

/-- Whether `e` is what a call of a method of `readMethods` may pass second: a constant, or an empty
list, dict or tuple display. -/
def isPlainDefault : expr SourceRange → Bool
  | .Constant .. => true
  | .List _ es _ | .Tuple _ es _ => es.val.isEmpty
  | .Dict _ ks vs => ks.val.isEmpty && vs.val.isEmpty
  | _ => false

/-- Whether a call of the method `m` with the positional arguments `args` and the keywords `kws` has
the form that `methodArgs` allows. -/
def readCallOk (m : String) (args : Array (expr SourceRange))
    (kws : Array (StrataPython.keyword SourceRange)) : Bool :=
  readMethods.contains m && kws.isEmpty && (args.size == 1 || args.size == 2) &&
    ((args[0]?).bind Admission.strLit?).isSome && (args[1]?).all isPlainDefault

/-- Whether node `n` is a call of a method of `readMethods`: the walk lists a call right before its
callee, so the next node is that method's attribute. -/
def isReadCall : Node SourceRange → Bool
  | .expr (.Call _ (.Attribute _ _ m _) _ _) => readMethods.contains m.val
  | _ => false

/-- Whether node `n` writes or deletes an attribute. -/
def isAttrWrite : Node SourceRange → Bool
  | .expr (.Attribute _ _ _ ctx) => Admission.isWrite ctx
  | _ => false

/-- Whether node `n` is one that `keyChanges` counts, other than the identifier `getattr`; `callee`
says whether `n` is the callee of a call of a method of `readMethods`. -/
def changesKeys (callee : Bool) : Node SourceRange → Bool
  | .expr (.Subscript _ _ _ ctx) => Admission.isWrite ctx
  | .stmt (.AugAssign ..) | .stmt (.Delete ..) => true
  | .expr (.Call _ (.Attribute _ _ m _) _ _) => !readMethods.contains m.val
  | .expr (.Attribute ..) => !callee
  | _ => false

/-- Whether node `n` is a method call of another form than `methodArgs` allows. -/
def badMethodCall : Node SourceRange → Bool
  | .expr (.Call _ (.Attribute _ _ m _) args kws) => !readCallOk m.val args.val kws.val
  | _ => false

/-- Whether node `n` is a call whose callee is neither a name nor a method call that `methodArgs`
allows, or an `import *`. A call of a name is checked against the names that the script binds once
the walk is done. -/
def badCallee (ids : Array String) : Node SourceRange → Bool
  | .expr (.Call _ f args kws) => match f with
    | .Attribute _ _ m _ => !readCallOk m.val args.val kws.val
    | .Name .. => false
    | _ => true
  | .stmt (.Import ..) | .stmt (.ImportFrom ..) => ids.contains "*"
  | _ => false

/-- Whether node `n` is a starred target. -/
def isStarredTarget : Node SourceRange → Bool
  | .expr (.Starred _ _ ctx) => Admission.isWrite ctx
  | _ => false

/-- Whether node `n` is a set display or a set comprehension. -/
def isSetBuilder : Node SourceRange → Bool
  | .expr (.Set ..) | .expr (.SetComp ..) => true
  | _ => false

/-- Whether node `n` has an exception handler with an `as` name. -/
def hasExceptName : Node SourceRange → Bool
  | .stmt (.Try _ _ hs _ _) | .stmt (.TryStar _ _ hs _ _) =>
    hs.val.any fun | .ExceptHandler _ _ n _ => n.val.isSome
  | _ => false

/-- Whether node `n` is a list, set or dict comprehension. -/
def isComprehension : Node SourceRange → Bool
  | .expr (.ListComp ..) | .expr (.SetComp ..) | .expr (.DictComp ..) => true
  | _ => false

/-- The identifiers of node `n` (`ids`, those of `nodeIdentifiers` split at the dots) that may bind
a name: all of them except those at a position that binds nothing (a name that is read, an
attribute's name, a keyword argument's name) and those that a module-level `def` or import binds
(`top`: `n` is a statement of the module body), i.e. the def's name and the import's names. Every
other position counts as a binding, so a position that the function doesn't name can only make
`callees` false. -/
def boundIdentifiers (top : Bool) (ids : Array String) : Node SourceRange → Array String
  | .expr (.Name _ _ (.Load _)) | .expr (.Attribute ..) | .expr (.Call ..) => #[]
  | .stmt (.FunctionDef _ _ args _ _ _ _ tps) =>
    if top then (argumentsIdentifiers args ++ typeParamsIdentifiers tps).map (·.1) else ids
  | .stmt (.Import ..) | .stmt (.ImportFrom ..) => if top then #[] else ids
  | _ => ids

/-- What the walk has found so far. -/
structure WalkState where
  facts : ScriptFacts := .empty
  /-- The names that the script binds other than by a module-level `def` or import. -/
  bound : Std.HashSet String := {}
  /-- The names that calls have as their callees, looked up in `bound` once the walk is done. -/
  callees : Array String := #[]
  /-- Whether the node before is a call of a method of `readMethods`, whose callee the current node
  is. -/
  afterReadCall : Bool := false
  deriving Inhabited

/-- The walk's step on node `n`; `top` says whether `n` is a statement of the module body. -/
def step (top : Bool) (st : WalkState) (n : Node SourceRange) : WalkState :=
  let ids := (splitIdentifiers n).map (·.1)
  let f := st.facts
  let f : ScriptFacts := {
    attrWrites := f.attrWrites || isAttrWrite n || ids.any reflectiveNames.contains,
    keyChanges := f.keyChanges || changesKeys st.afterReadCall n || ids.contains "getattr",
    methodArgs := f.methodArgs && !badMethodCall n,
    callees := f.callees && !badCallee ids n,
    starredTargets := f.starredTargets || isStarredTarget n,
    classDefs := f.classDefs || n matches .stmt (.ClassDef ..),
    setBuilders := f.setBuilders || isSetBuilder n || ids.any setBuilderNames.contains,
    exceptNames := f.exceptNames || hasExceptName n,
    comprehensions := f.comprehensions + if isComprehension n then 1 else 0 }
  { facts := f,
    bound := (boundIdentifiers top ids n).foldl (·.insert ·) st.bound,
    callees := match n with
      | .expr (.Call _ (.Name _ x _) _ _) => st.callees.push x.val
      | _ => st.callees,
    afterReadCall := isReadCall n }

/-- The facts of the admitted tree `stmts`, from one walk over its nodes, all of `main`, the helpers
and the comprehensions, with one hash set of the names that the script binds. -/
def scriptFacts (stmts : Array (stmt SourceRange)) : ScriptFacts :=
  let st := stmts.foldl (fun st s =>
    ((AstWalk.walkStmt #[] s).foldl (fun (st, top) n => (step top st n, false)) (st, true)).1)
    ({} : WalkState)
  { st.facts with callees := st.facts.callees && st.callees.all (!st.bound.contains ·) }

/-! ## The models -/

/-- The facts of the model modules that the entries read. -/
structure ModelFacts where
  /-- No model module declares a class. PySpec reads a TypedDict only in the functional form, as a
  type definition, so no class is a TypedDict. -/
  noClass : Bool
  /-- Every function that a task model declares has the return type None. -/
  taskReturnsNone : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Whether the type `t` is exactly None. -/
def isNoneType (t : Specs.SpecType) : Bool :=
  t.intLits.isEmpty && t.stringLits.isEmpty && t.typedDicts.isEmpty && t.idents.size == 1 &&
    t.idents.all fun i => i.name == PythonIdent.noneType && i.args.isEmpty

/-- The facts of the model inputs `models`, of which those named in `taskModels` are the task
models, from one pass over their signatures. -/
def modelFacts (taskModels : List String) (models : Array PySpec.ModelInput) : ModelFacts :=
  let tasks : Std.HashSet String := Std.HashSet.ofList taskModels
  models.foldl (fun f m =>
    let task := tasks.contains (toString m.module)
    m.sigs.foldl (fun (f : ModelFacts) s => match s with
      | .classDef _ => { f with noClass := false }
      | .functionDecl d =>
        if task then { f with taskReturnsNone := f.taskReturnsNone && isNoneType d.returnType } else f
      | _ => f) f) { noClass := true, taskReturnsNone := true }

/-! ## The premises and the lowering -/

/-- The role of the runtime's premise that a model call changes none of the script's objects. -/
def modelFramesRole : String := "model-frames"

/-- The role of the runtime's premise that every value that a model call returns has an exact
built-in type. -/
def answerValuesRole : String := "answer-values"

/-- The roles of `roleSentences` that the manifest `m` maps to one of its trusted entries whose text
is exactly the role's sentence, each with that entry's id. -/
def mappedPremises (m : Manifest) : List (String × String) :=
  roleSentences.filterMap fun (role, sentence) =>
    match m.premises.find? (·.1 == role) with
    | some (_, id) => if m.rules.trusted.contains (.text id sentence) then some (role, id) else none
    | none => none

/-- Whether the lowering that this build runs checks each of the following, and fails a check where
one doesn't hold. For a value that a model call returns, the check may rest on the premise
answer-values; it assumes nothing else.
- Each source that a comprehension or one of its `for` clauses loops over is a list.
- The values that an operation reads or works on are the operands of `in`, `not in`, `+` and `not`,
  the operands of a comparison, the value of a truth test, the tuple that an unpacking reads, the
  object whose item is read and the key of that item, the object whose attribute is read, the object
  whose `get` method is called and the arguments of that call, and the argument of `len`. Each of
  them, every key, value and element at any depth of a tuple, list or dict that an operation
  compares, tests or hashes, and every stored key that a dict lookup compares, is exactly a str, int,
  bool, None, tuple, list or dict. On any other value, a float among them, the check fails.
- Every value that an operation hashes is exactly a str, int, bool or None: the keys of a dict
  display and of a dict comprehension, the elements of a set comprehension, the key of an item read
  on a dict, the left operand of `in` on a dict, and the key that `get` looks up.
- No value that the lowered program reads is a float: the lowering represents none.
It lowers every operation as an inline fragment that tests its operands' type tags. This build has
no lowering, so it is false. -/
def loweringChecksTags : Bool := false

/-! ## The evidence and the entries -/

/-- The evidence of a run that the entries read. -/
structure Evidence where
  /-- The rejections of the rule set for scripts that call AWS on the admitted tree, when the
  manifest names the rule set and it ran in this run; none otherwise. -/
  aws : Option (Array Admission.AwsScript.Rejection)
  walk : ScriptFacts
  models : ModelFacts
  /-- `mappedPremises` of the manifest. -/
  premises : List (String × String)
  /-- `loweringChecksTags` of the lowering that the run reaches. -/
  lowering : Bool
  /-- The number of comprehension operations of the inlined module that the comprehension-effects
  check cleared, when it ran and passed; none otherwise. -/
  compEffects : Option Nat
  deriving Inhabited

/-- Whether the rule set for scripts that call AWS ran in this run and rejected nothing. -/
def Evidence.awsPassed (ev : Evidence) : Bool :=
  match ev.aws with
  | some rs => rs.isEmpty
  | none => false

/-- The evidence of a run with the manifest `m`: the rule set's rejections `aws` (none when it didn't
run), the walk of the admitted tree `admitted`, the model inputs `models`, the lowering's
statement `lowering` and the comprehension-effects check's count `compEffects`. -/
def Evidence.of (m : Manifest) (aws : Option (Array Admission.AwsScript.Rejection))
    (admitted : Array (stmt SourceRange)) (models : Array PySpec.ModelInput) (lowering : Bool)
    (compEffects : Option Nat) : Evidence :=
  { aws, walk := scriptFacts admitted, models := modelFacts (m.taskModels.map (·.module)) models,
    premises := mappedPremises m, lowering, compEffects }

/-- What an entry read when it cleared its rule: the rule's id, and each evidence value that it
read, by name, as text. -/
structure Clearance where
  entry : String
  read : List (String × String)
  deriving DecidableEq, Repr, Inhabited

/-- One condition of an entry: the evidence value that it reads, by name and as text, and whether
the condition holds. -/
structure Need where
  name : String
  value : String
  holds : Bool

/-- The condition that the rule set for scripts that call AWS ran and passed. -/
def needAws (ev : Evidence) : Need :=
  { name := "aws", holds := ev.awsPassed,
    value := match ev.aws with
      | some rs => s!"{rs.size} rejections"
      | none => "not run" }

/-- The condition that the walk found no construct of the kind `name` (`found`). -/
def needNo (name : String) (found : Bool) : Need := { name, value := toString found, holds := !found }

/-- The condition that the fact `name` (`b`) holds. -/
def needYes (name : String) (b : Bool) : Need := { name, value := toString b, holds := b }

/-- The condition that the manifest maps the premise of role `role`. -/
def needPremise (ev : Evidence) (role : String) : Need :=
  match ev.premises.find? (·.1 == role) with
  | some (_, id) => { name := s!"premise {role}", value := id, holds := true }
  | none => { name := s!"premise {role}", value := "unmapped", holds := false }

/-- The condition that the comprehension-effects check passed, and cleared as many comprehension
operations as the admitted tree has comprehensions. -/
def needCleared (ev : Evidence) : Need :=
  match ev.compEffects with
  | some n => { name := "compEffects", value := s!"{n} of {ev.walk.comprehensions}",
                holds := n == ev.walk.comprehensions }
  | none => { name := "compEffects", value := "absent", holds := false }

/-- An entry: the rule that it clears for `__main__`, and the clearance that it gives on a run's
evidence, if the evidence clears the rule. -/
structure Entry where
  rule : AnalysisRule
  clears : Evidence → Option Clearance

/-- The entry for the rule `rule` that clears it when every condition of `needs` holds. -/
def Entry.of (rule : AnalysisRule) (needs : Evidence → List Need) : Entry :=
  { rule, clears := fun ev =>
      let ns := needs ev
      if ns.all (·.holds) then some { entry := rule.id, read := ns.map fun n => (n.name, n.value) }
      else none }

/-- The entries, one per analysis-based rule, in the order of `AnalysisRule.all`. Each needs the
rule set for scripts that call AWS to have run and passed. The syntactic ones say that the rule's
case can't arise in the script; two rest on the lowering's checks too (`nan-key`,
`model-special-methods`); `comprehension-effects` rests on the comprehension-effects check of the
inlined module, which must have cleared every comprehension of the admitted tree, so that none was
lost on the way, and on the lowering's checks. -/
def entries : List Entry := [
  -- The script writes no attribute by any route.
  .of .firstWriteAfterInit fun ev => [needAws ev, needNo "attrWrites" ev.walk.attrWrites],
  -- The script changes no dict or set, other than a comprehension's additions to its own result,
  -- and a model call changes none of the script's objects.
  .of .mutationDuringIteration fun ev =>
    [needAws ev, needNo "keyChanges" ev.walk.keyChanges, needPremise ev modelFramesRole],
  -- No class in the script or the models, and every value that a model returns has a built-in type,
  -- even one that the model declares `-> Any` (the premise answer-values), so every iterated value
  -- has a built-in type, which defines `__iter__`.
  .of .getitemIteration fun ev =>
    [needAws ev, needNo "classDefs" ev.walk.classDefs, needYes "models.noClass" ev.models.noClass,
     needPremise ev answerValuesRole],
  -- No store, delete or changing method on any dict.
  .of .typedDictShape fun ev => [needAws ev, needNo "keyChanges" ev.walk.keyChanges],
  -- No class, and no attribute write.
  .of .classMemberWrite fun ev =>
    [needAws ev, needNo "classDefs" ev.walk.classDefs, needNo "attrWrites" ev.walk.attrWrites],
  -- No attribute write.
  .of .instanceKindChange fun ev => [needAws ev, needNo "attrWrites" ev.walk.attrWrites],
  -- The lowering fails a check on every float, and checks every hashed key, which for a value of a
  -- model answer rests on the premise answer-values; no set is built, and no key is added by a method.
  .of .nanKey fun ev =>
    [needAws ev, needYes "lowering" ev.lowering, needNo "setBuilders" ev.walk.setBuilders,
     needNo "keyChanges" ev.walk.keyChanges, needPremise ev answerValuesRole],
  -- The comprehension-effects check passed on every comprehension, on the lowering's checks, which
  -- rest on the premise answer-values for model answers; no call in a comprehension's first iterable
  -- changes a key, and a model call changes none of the script's objects (the premise model-frames).
  .of .comprehensionEffects fun ev =>
    [needAws ev, needYes "lowering" ev.lowering, needCleared ev, needNo "keyChanges" ev.walk.keyChanges,
     needYes "methodArgs" ev.walk.methodArgs, needPremise ev modelFramesRole, needPremise ev answerValuesRole],
  -- The rule set allows `getattr`, `hasattr` and `setattr` only with a str constant name, and
  -- admission's rule `rebinding` refuses every other binding of these names.
  .of .computedAttributeName fun ev => [needAws ev],
  -- No starred target.
  .of .starredSource fun ev => [needAws ev, needNo "starredTargets" ev.walk.starredTargets],
  -- No model class, and every model value is a value of an exact built-in type or a task model's
  -- None, which the script doesn't change and whose type tags the lowering tests.
  .of .modelSpecialMethods fun ev =>
    [needAws ev, needYes "lowering" ev.lowering, needYes "models.noClass" ev.models.noClass,
     needYes "models.taskReturnsNone" ev.models.taskReturnsNone,
     needNo "exceptNames" ev.walk.exceptNames, needNo "keyChanges" ev.walk.keyChanges,
     needNo "attrWrites" ev.walk.attrWrites, needPremise ev answerValuesRole],
  -- Every call is resolved by syntax, and no method call and no write (of an attribute or an item,
  -- or by an augmented assignment) can put a callable where a model may reach it.
  .of .modelCallbacks fun ev =>
    [needAws ev, needYes "callees" ev.walk.callees, needYes "methodArgs" ev.walk.methodArgs,
     needNo "attrWrites" ev.walk.attrWrites, needNo "keyChanges" ev.walk.keyChanges]]

/-- The clearance of rule `r` for `__main__` on the evidence `ev`, if its entry gives one. -/
def clearance (r : AnalysisRule) (ev : Evidence) : Option Clearance :=
  (entries.find? (·.rule == r)).bind (·.clears ev)

/-! ## Rule U -/

/-- The analysis-based rules that admission's verdict `v` leaves unchecked, each with its module:
for the script, every rule of `AnalysisRule.all` that the verdict doesn't list as checked for it (so
also a rule that it lists neither as checked nor as unchecked); for another module, each rule that
the verdict lists as unchecked for it. -/
def uncheckedRules (v : Admission.Verdict) : Array (String × AnalysisRule) :=
  let checked := v.checked.filter (·.module == scriptModule)
  (AnalysisRule.all.filter fun r => !checked.any (·.rule == r)).toArray.map (scriptModule, ·) ++
    (v.unchecked.filter (·.module != scriptModule)).map fun u => (u.module, u.rule)

/-- Rule U: the rules that admission's verdict `v` leaves unchecked and that no entry clears on the
evidence `ev`, each with its module. Only `__main__` has entries. -/
def uncoveredRules (v : Admission.Verdict) (ev : Evidence) : Array UncoveredRule :=
  (uncheckedRules v).filterMap fun (m, r) =>
    if m == scriptModule && (clearance r ev).isSome then none
    else some { module := m, rule := r.id }

end

end -- public section

end StrataPython.Dyn.Verify.RuleU
