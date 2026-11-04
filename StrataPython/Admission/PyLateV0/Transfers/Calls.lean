/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Typed transfers for user calls and construction.

The service boundary contains only recursive body execution. Argument binding,
annotation checks, dispatch rows, completion routing, allocation, class
lookup, and summary bookkeeping are explicit first-order rule data interpreted
by the generic executor below.
-/
module

public import StrataPython.Admission.PyLateV0.RuleLang.Plan
public import StrataPython.Admission.PyLateV0.Transfers.Statements

@[expose] public section

namespace StrataPython.Admission.PyLateV0.RuleDriven.Calls

open StrataPython.Admission.PyLateV0
open StrataPython.Admission.PyLateV0.RuleDriven

structure Services where
  executeBody : List Stmt -> AState -> M Completion

inductive CallCompletionRule
  | ordinary
  | eagerGenerator
  /-- No body to run: answer from the declared return annotation, having checked
      the arguments against the parameter annotations. -/
  | contractOnly
deriving Repr, Inhabited, BEq

structure ParameterRule where
  name       : String
  annotation : Option Ann
  default    : Option Expr
deriving Inhabited

structure UserCallRule where
  qualifiedName   : String
  signature       : Signature
  parameters      : List ParameterRule
  returnAnnotation : Option Ann
  body            : List Stmt
  locals          : Fset String
  completion      : CallCompletionRule
deriving Inhabited

structure TypedDictConstructionRule where
  name      : String
  signature : Signature
  fields    : List FieldDecl
deriving Inhabited

structure BuiltinExceptionConstructionRule where
  className : String
  signature : Signature
deriving Inhabited

structure InitializerRule where
  owner              : String
  call               : UserCallRule
  requiresNoneReturn : Bool
deriving Inhabited

structure ClassConstructionRule where
  name            : String
  layout          : Fset String
  frozenDataclass : Bool
  initializer     : Option InitializerRule
  fallbackSignature : Signature
deriving Inhabited

inductive ConstructionRule
  | builtinException (rule : BuiltinExceptionConstructionRule)
  | typedDict (rule : TypedDictConstructionRule)
  | userClass (rule : ClassConstructionRule)
  | unresolved (className : String)
deriving Inhabited

inductive DispatchOutcome
  | userCall (rule : UserCallRule)
  /-- A call of an instance: its class's `__call__`, with the instance as the first argument. -/
  | instanceCall (rule : UserCallRule) (receiver : AbsVal)
  | construct (rule : ConstructionRule)
  | deferred (detail : String)
  | typeError
  | inert
deriving Inhabited

structure DispatchRow where
  selector : String
  outcome  : DispatchOutcome
deriving Inhabited

structure ValueDispatchRule where
  description : String
  rows        : List DispatchRow
deriving Inhabited

inductive Rule
  | userCall (rule : UserCallRule)
  | construct (rule : ConstructionRule)
  | dispatch (rule : ValueDispatchRule)
deriving Inhabited

structure Input where
  arguments : List AbsVal := []
  keywords  : List (String × AbsVal) := []
deriving Inhabited

/-- PyLate v0 lets a call raise RecursionError only when the call is at least this many calls
    deep. CPython raises RecursionError at 1000 frames. So this is sound only when at most 800
    frames are below the analysed code: below the module, or below the caller of a
    function that PyLate v0 analyses from its annotations. Every result of PyLate v0 assumes
    this, and docs/PythonToDyn.md §6.10 states it for the rules that the admission verdict reports
    as checked and for the facts.

    CLAIM call-depth: a call deep in a chain of calls may raise RecursionError. -/
def deepCallDepth : Nat := 200

def machineRaise (position : Pos) (cls : String)
    (state : AState) : M Flow := do
  let modeled <- mraise position {} state [cls]
  let raisedState := modeled.st.getD state
  pure {
    raised := {
      cases := modeled.tags.map fun raisedClass => {
        cls := raisedClass
        value := AbsVal.bot
        state := raisedState
        origin := position
      }
    }
  }

/-- `env`, with the variables of `caller` that point to a recent block, under
    `AState.callerPrefix`. -/
def withCallerRefs (caller : AState) (env : Std.HashMap String AbsVal) :
    Std.HashMap String AbsVal :=
  caller.env.fold (init := env) fun acc x v =>
    if v.locs.any (·.recent) then acc.insert (AState.callerPrefix ++ x) v else acc

/-- Only the environment is caller-local: the heap and the emptiness
    component are keyed by location and survive the call. A caller's variable that the callee
    carried (`withCallerRefs`) takes the callee's copy, which the callee's folds renamed.

    CLAIM call-keeps-caller-objects: an object that the caller holds keeps its contents when the
    call allocates another object at the same site. -/
def restoreCaller (caller callee : AState) : AState :=
  let env := caller.env.fold (init := caller.env) fun acc x _ =>
    match callee.env[AState.callerPrefix ++ x]? with
    | some v => acc.insert x v
    | none => acc
  { callee with env, frames := caller.frames }

def restoreRaised (caller : AState)
    (raised : RaisedFlow) : RaisedFlow :=
  {
    cases := raised.cases.map fun raisedCase =>
      { raisedCase with state := restoreCaller caller raisedCase.state }
  }

def typedDictKeys (fields : List FieldDecl) : AbsVal :=
  fields.foldl
    (fun result field => result.join (strLitV field.name))
    AbsVal.bot

-- -------------------------------------------------------------- local scope

partial def targetLocalNames : Target -> Fset String
  | .tname _ name => [name]
  | .ttuple _ targets =>
    targets.foldl
      (fun names target => Fset.union (targetLocalNames target) names) []
  | .tattr .. | .tsub .. => []

mutual
  partial def statementLocalNames : Stmt -> Fset String
    | .assign _ target _ => targetLocalNames target
    | .annAssign _ name _ => [name]
    | .ifS _ _ yes no | .whileS _ _ yes no =>
      Fset.union (bodyLocalNames yes) (bodyLocalNames no)
    | .forS _ target _ body orelse =>
      Fset.union (targetLocalNames target)
        (Fset.union (bodyLocalNames body) (bodyLocalNames orelse))
    | .tryS _ body handlers orelse finalbody =>
      let handlerNames := handlers.foldl (fun names handler =>
        match handler with
        | .mk _ _ target handlerBody =>
          let names := Fset.union (bodyLocalNames handlerBody) names
          match target with
          | some name => Fset.insert name names
          | none => names) []
      Fset.union (bodyLocalNames body) <|
        Fset.union handlerNames <|
          Fset.union (bodyLocalNames orelse) (bodyLocalNames finalbody)
    | .delS _ target => targetLocalNames target
    | .exprS .. | .ret .. | .brk .. | .cont .. | .pass ..
    | .raiseS .. | .assertS .. => []

  partial def bodyLocalNames (body : List Stmt) : Fset String :=
    body.foldl
      (fun names statement =>
        Fset.union (statementLocalNames statement) names) []
end

def functionLocalNames (function : FuncDef) : Fset String :=
  Fset.union (function.params.map (·.name))
    (bodyLocalNames function.body)

/--CLAIM call-binds-positional-then-keyword: arguments bind positionally then
    by keyword; a duplicate, an unexpected keyword, a positional-only parameter passed by
    keyword, and a missing parameter are each a `TypeError`.
-/
def compileUserCallRule (qualifiedName : String)
    (function : FuncDef) : UserCallRule :=
  {
    qualifiedName
    signature := {
      parameters := function.params.map fun parameter => {
        name := parameter.name
        kind := if parameter.posOnly then .positionalOnly else .positionalOrKeyword
        required := parameter.default.isNone
      }
    }
    parameters := function.params.map fun parameter => {
      name := parameter.name
      annotation := parameter.ann
      default := parameter.default
    }
    returnAnnotation := function.retAnn
    body := function.body
    locals := functionLocalNames function
    completion :=
      if function.isStub then .contractOnly
      else if function.isGen then .eagerGenerator else .ordinary
  }

def enterCall (position : Pos) (rule : UserCallRule) : M Unit :=
  modify fun context => {
    context with
    callStack := rule.qualifiedName :: context.callStack
    localScopes := rule.locals :: context.localScopes
    ctxStack := s!"{rule.qualifiedName}:{position.line}" :: context.ctxStack
    -- The same frame, as a node path rather than a rendered line, so two calls on
    -- one source line are two contexts.
    ctxFrames :=
      (position.id, mixHash (ctxDigest context) position.id.digest)
        :: context.ctxFrames
  }

def leaveCall : M Unit :=
  modify fun context => {
    context with
    callStack := context.callStack.drop 1
    localScopes := context.localScopes.drop 1
    ctxStack := context.ctxStack.drop 1
    ctxFrames := context.ctxFrames.drop 1
  }

-- --------------------------------------------------------- argument binding

def bindParameters (position : Pos) (rule : UserCallRule)
    (arguments : List AbsVal) (keywords : List (String × AbsVal))
    (state : AState) : M (Except BindError (List (String × AbsVal))) := do
  let input : CallInput := { positional := arguments, keywords }
  match rule.signature.bind input with
  | .error error => pure (.error error)
  | .ok bound =>
    let mut environment : List (String × AbsVal) := []
    let classes := (<- get).classes
    for parameter in rule.parameters do
      let mut value := (bound.parameters.find? (·.1 == parameter.name))
        |>.map (·.2) |>.getD AbsVal.bot
      if value.isBot then
        match parameter.default with
        | some _ =>
          oblige position "default-arg"
            s!"{rule.qualifiedName}: parameter {parameter.name} takes its default"
          -- Defaults are evaluated once at definition time, but the current
          -- syntax stores only their expression, not the captured value.
          value := anyV
        | none => pure ()
      if let some annotation := parameter.annotation then
        -- Interface annotations are assume-guarantee: asserted at the call,
        -- assumed in the body. `assumeAnn` keeps the slice of the argument that
        -- satisfies the annotation, and that slice is what the body is analysed
        -- against -- which is what makes the analysis modular, one analysis per
        -- function rather than one per caller.
        --
        -- The slice that does *not* satisfy it aborts. That is a declared
        -- semantics, not a claim about CPython: CPython accepts the ill-typed
        -- argument and only raises later, if the body ever uses it in a way that
        -- raises. We stop at the call instead, because continuing would mean
        -- either believing the annotation of a value that violates it or
        -- widening the parameter back to what actually arrived, and the second
        -- gives up the modularity the annotation buys. Uncatchable, and never
        -- modelled as an edge, for the reason `uncatchableCategories` records.
        --
        -- Three outcomes, matching the three cases the caller can be in:
        --   entailed  -- nothing to prove
        --   partial   -- the good slice continues, the bad slice aborts
        --   disjoint  -- everything aborts, and the extra obligation says so,
        --                because a body analysed against bottom yields bottom
        --                and would make the rest of the caller vacuously fine
        let assumed := assumeAnn classes value annotation
        if !annEntailedDeep 16 classes state value annotation then
          if assumed.isBot && !value.isBot then
            oblige position "param-annotation-violated"
              s!"{rule.qualifiedName}: no value the caller can pass satisfies the annotation on {parameter.name}"
          else
            oblige position "param-annotation"
              s!"{rule.qualifiedName}: argument for {parameter.name} must satisfy its annotation"
          -- The `Exc` is discarded, and soundly: `contract` is absent from
          -- `policyCategories`, so `Policy.aborts` takes its fail-closed branch
          -- under every preset and `mraise` returns the input unchanged. The
          -- Lean suite pins that rather than leaving it incidental.
          let _ ← mraise position {} state ["TypeError"] (some "contract")
        value := assumed
      environment := environment ++ [(parameter.name, value.reduce)]
    pure (.ok environment)

-- -------------------------------------------------------------- completions

def joinedCompletionState (completion : Completion) : Option AState :=
  Id.run do
    let mut state := completion.normal
    if let some (_, returnedState) := completion.returned then
      state := joinOpt state (some returnedState)
    state := joinOpt state completion.broke
    state := joinOpt state completion.continued
    for raised in completion.raised.cases do
      state := joinOpt state (some raised.state)
    return state

def normalFunctionResult (caller : AState)
    (completion : Completion) : Option Normal :=
  let fellThrough := completion.normal.map fun state =>
    (V [.tnone], restoreCaller caller state)
  let returned := completion.returned.map fun (value, state) =>
    (value, restoreCaller caller state)
  joinNormal fellThrough returned

def finishFunction (position : Pos) (rule : UserCallRule)
    (caller : AState)
    (completion : Completion) : M Flow := do
  if completion.broke.isSome then
    oblige position "invalid-completion"
      s!"{rule.qualifiedName}: break escaped the function body"
  if completion.continued.isSome then
    oblige position "invalid-completion"
      s!"{rule.qualifiedName}: continue escaped the function body"
  let raised := restoreRaised caller completion.raised
  match normalFunctionResult caller completion with
  | none => pure { raised }
  | some (rawValue, normalState) =>
    let mut value := rawValue
    if let some annotation := rule.returnAnnotation then
      let classes := (<- get).classes
      if !annEntailedDeep 16 classes normalState value annotation then
        oblige position "return-annotation"
          s!"{rule.qualifiedName}: returned value must satisfy the return annotation"
      let assumed := assumeAnn classes value annotation
      -- No returned value satisfies the annotation, so the caller continues from nothing.
      if assumed.isBot && !value.isBot then
        oblige position "return-annotation-violated"
          s!"{rule.qualifiedName}: no value the function can return satisfies its return annotation"
      value := assumed
    pure {
      normal := (Flow.ofNormal value normalState).normal
      raised
    }

-- ---------------------------------------------------------- recursion calls

def recursionValue (rule : UserCallRule) : M AbsVal := do
  match rule.returnAnnotation with
  | none => pure anyV
  | some annotation =>
    let context <- get
    match annTags context.classes annotation with
    | none => pure anyV
    | some tags =>
      let value := (V tags).reduce
      if value.isBot && !tags.isEmpty then
        pure anyV
      else if tags.any (fun tag => tag.isRef) then
        -- The annotation tag alone has no allocation witness.
        pure anyV
      else
        pure value

-- -------------------------------------------------------------- generators

def recordGeneratorExceptions (site : NodeId)
    (classes : Fset String) : M Unit :=
  modify fun context => {
    context with
    genExc :=
      match context.genExc.find? (·.1 == site) with
      | some _ =>
        context.genExc.map fun (oldSite, oldClasses) =>
          if oldSite == site then
            (oldSite, Fset.union classes oldClasses)
          else
            (oldSite, oldClasses)
      | none => context.genExc ++ [(site, classes)]
  }

def finishGenerator (position : Pos) (qualifiedName : String)
    (caller : AState) (completion : Completion)
    (yielded : List AbsVal) : M Flow := do
  let element := yielded.foldl AbsVal.join AbsVal.bot
  let bodyState := (joinedCompletionState completion).getD caller
  let postBody : AState := restoreCaller caller bodyState
  let (generator, allocated, allocLoc) := allocate postBody position.id .gen []
  let location := allocLoc
  -- A new generator is empty only if its body yields nothing; otherwise it may yield.
  let initialized := strongEmptinessUpdate (allocated.heapSet location .elem element) location
    (if element.isBot then .empty else .top)
  recordGeneratorExceptions position.id
    (← excsAfterGenM completion.raised.classes)
  oblige position "special-method"
    s!"generator {qualifiedName} analyzed eagerly: suspension interleaving asserted away"
  pure (Flow.ofNormal generator initialized)

-- ------------------------------------------------------------ rule planning

/-- The constructor of a builtin exception class, with CPython 3.12's signature. Most take any
positional arguments and no keywords. `UnicodeDecodeError` and `UnicodeEncodeError` take exactly
five, `AttributeError` takes the keywords `name` and `obj`, and `NameError` and
`UnboundLocalError` take `name`. -/
def builtinExceptionRule
    (className : String) : BuiltinExceptionConstructionRule :=
  let optionalKeyword (name : String) : Parameter :=
    { name, kind := .keywordOnly, required := false }
  {
    className
    signature :=
      if className == "UnicodeDecodeError" || className == "UnicodeEncodeError" then
        { parameters := ["encoding", "object", "start", "end", "reason"].map fun name =>
            { name, kind := .positionalOnly } }
      else if className == "AttributeError" then
        { parameters := [optionalKeyword "name", optionalKeyword "obj"], varPos := true }
      else if className == "NameError" || className == "UnboundLocalError" then
        { parameters := [optionalKeyword "name"], varPos := true }
      else { varPos := true }
  }

def typedDictRule (info : ClassInfo) : TypedDictConstructionRule :=
  {
    name := info.name
    signature := {
      parameters := [{
        name := "mapping"
        kind := .positionalOnly
        required := false
      }]
      varKw := true
    }
    fields := info.fields
  }

def compileConstructionRule (className : String) : M ConstructionRule := do
  let context <- get
  match context.classes.getCls? className with
  | none =>
    if builtinExcs.contains className then
      pure (.builtinException (builtinExceptionRule className))
    else
      pure (.unresolved className)
  | some info =>
    if info.isTypedDict then
      pure (.typedDict (typedDictRule info))
    else
      let resolved <- resolveMethodM className "__init__"
      let initializer := resolved.map fun (owner, function) => {
        owner
        call := compileUserCallRule s!"{owner}.__init__" function
        requiresNoneReturn := true
      }
      pure (.userClass {
        name := className
        layout := info.layout
        frozenDataclass := info.isDataclass
        initializer
        -- An exception class without `__init__` takes what its nearest builtin base takes, e.g.
        -- `name=` for a subclass of AttributeError.
        fallbackSignature := if info.isExc then
            (builtinExceptionRule ((info.fullMro.find? builtinExcs.contains).getD
              "BaseException")).signature
          else {}
      })

/-- The rows of a call through a value: a function, a class to construct, or an instance.

    CLAIM call-instance-runs-dunder-call: calling an instance runs its class's `__call__`, with
    the instance as the first argument; an instance without one raises TypeError.
-/
def compileValueDispatchRule (description : String)
    (callee : AbsVal) : M ValueDispatchRule := do
  let funcs := (<- get).funcs
  let mut rows : List DispatchRow := []
  for tag in callee.tags do
    match tag with
    | .tfunc =>
      for functionName in callee.funcs do
        let outcome := match funcs.find? (·.1 == functionName) with
          | some (_, function) =>
            DispatchOutcome.userCall
              (compileUserCallRule functionName function)
          | none => .deferred s!"unresolved function {functionName}"
        rows := rows ++ [{ selector := "func", outcome }]
    | .ttype =>
      for className in callee.classes do
        rows := rows ++ [{
          selector := s!"type:{className}"
          outcome := .construct (<- compileConstructionRule className)
        }]
    | .tobj className =>
      let outcome := match ← resolveMethodM className "__call__" with
        | some (owner, function) =>
          DispatchOutcome.instanceCall (compileUserCallRule s!"{owner}.__call__" function)
            (callee.restrictTags [tag])
        | none => .typeError
      rows := rows ++ [{ selector := tag.render, outcome }]
    | .tany =>
      rows := rows ++ [{
        selector := "any"
        outcome := .deferred "unknown callable"
      }]
    | .tunbound | .tuninit =>
      rows := rows ++ [{ selector := tag.render, outcome := .inert }]
    | _ =>
      rows := rows ++ [{ selector := tag.render, outcome := .typeError }]
  pure { description, rows }

def dispatchOutcomeText : DispatchOutcome -> String
  | .userCall rule => rule.qualifiedName
  | .instanceCall rule _ => rule.qualifiedName
  | .construct (.builtinException rule) =>
    s!"construct {rule.className}"
  | .construct (.typedDict rule) => s!"construct {rule.name}"
  | .construct (.userClass rule) => s!"construct {rule.name}"
  | .construct (.unresolved className) =>
    s!"construct unresolved {className}"
  | .deferred _ => "deferred"
  | .typeError => "!TypeError"
  | .inert => "inert"

-- ----------------------------------------------------------- generic engine

def checkInitializedFields (position : Pos)
    (rule : ClassConstructionRule) (location : Loc)
    (state : AState) : M Unit := do
  for field in rule.layout do
    let value := state.heapGet location (.field field)
    if Tag.tuninit ∈ value.tags then
      if (value.withoutTags [.tuninit]).isBot then
        oblige position "init-missing"
          s!"{rule.name}.{field}: no path through __init__ initializes this field"
      else
        oblige position "init-conditional"
          s!"{rule.name}.{field}: some path through __init__ leaves this field uninitialized"

/-- Whether the object at `location` stays reachable after its `__init__` raised `value` in
`state`: the exception or a cell of another object may hold it, e.g. a list that `__init__`
appended `self` to. No name holds it: the raised state has the caller's names, which were bound
before the object existed. -/
def escapesFailedInit (location : Loc) (value : AbsVal) (state : AState) : Bool :=
  location ∈ value.locs ||
    state.heap.fold (fun found key cell => found || (key.1 != location && location ∈ cell.locs))
      false

/-- File `init-conditional` for each field of the object at `location` that its `__init__` may
not have initialized before it raised, when the object stays reachable (`escapesFailedInit`): a
later store to such a field is a first write after construction. -/
def checkFieldsAfterFailedInit (position : Pos) (rule : ClassConstructionRule)
    (location : Loc) (raised : RaisedFlow) : M Unit := do
  for case in raised.cases do
    let fields := rule.layout.filter fun field =>
      Tag.tuninit ∈ (case.state.heapGet location (.field field)).tags
    -- The fields are tested first, so that the heap is searched only when one may be unset.
    if !fields.isEmpty && escapesFailedInit location case.value case.state then
      for field in fields do
        oblige position "init-conditional"
          s!"{rule.name}.{field}: __init__ may raise before it initializes this field, and the object stays reachable"

mutual
  /-- Generic interpreter for closed call, construction, and dispatch rules. -/
  partial def execute (services : Services) (position : Pos)
      (rule : Rule) (input : Input) (state : AState) : M Flow := do
    match rule with
    | .userCall call =>
      executeUserCall services position call input state
    | .construct construction =>
      executeConstruction services position construction input state
    | .dispatch dispatch =>
      executeDispatch services position dispatch input state

  partial def executeUserCall (services : Services) (position : Pos)
      (rule : UserCallRule) (input : Input) (state : AState) : M Flow := do
    -- Out of budget: the run is marked, and the call is not analysed. Every call of a user
    -- function comes here: a direct call, a constructor's `__init__`, or a call through a value.
    if !(← spendOn state) then return {}
    markCalled rule.qualifiedName
    let bound <- bindParameters position rule input.arguments input.keywords state
    let .ok environment := bound
      | resCase position "call" s!"{rule.qualifiedName}(...)"
          "signature" "!TypeError"
        return <- machineRaise position "TypeError" state
    let callStack := (<- get).callStack
    if callStack.contains rule.qualifiedName then
      -- Fail closed. `Syntax/Check.lean` rejects the cycles it can see, so this
      -- only fires for one reached through a computed callee. Assuming the
      -- declared return annotation here was optimistic in three ways at once:
      -- it assumed the deeper levels raise nothing, write nothing, and return
      -- something the annotation covers. Measured, all three are false --
      -- `../doc/RECURSION_CONTRACTS.md` has the cases.
      oblige position "recursion-unsupported"
        s!"recursive re-entry of {rule.qualifiedName} through a computed callee: no checked contract exists to summarise it"
      resCase position "call" s!"{rule.qualifiedName}(...)" "func" "!recursion"
      return <- machineRaise position "RecursionError" state
    if rule.completion == .contractOnly then
      -- The arguments were bound and their annotations checked above; there is no
      -- body to enter. `recursionValue` is the same "assume the declared return
      -- annotation" step the recursion cut-off uses, which is exactly what a
      -- contract-only call means.
      resCase position "call" s!"{rule.qualifiedName}(...)" "func" "contract only"
      oblige position "stub-contract"
        s!"{rule.qualifiedName} has no body: its declared types are assumed"
      return Flow.ofNormal (<- recursionValue rule) state
    -- CPython raises RecursionError once the stack holds about 1000 frames. Without a
    -- recursion, a chain of calls deep enough can still reach that; PyLate v0 assumes that a
    -- stack below `deepCallDepth` frames doesn't.
    let deepRaise ← if callStack.length + 1 ≥ deepCallDepth then do
        resCase position "call" s!"{rule.qualifiedName}(...)" "func" "!RecursionError"
        machineRaise position "RecursionError" state
      else pure {}
    enterCall position rule
    -- `bindParameters` builds the frame as an ordered list, because binding order
    -- is part of the signature; the state stores it as a map.
    let calleeState : AState :=
      { state with
        env := withCallerRefs state (environment.foldl
          (init := ({} : Std.HashMap String AbsVal))
          (fun acc (name, value) => acc.insert name value))
        frames := state.frames.push position.id }
    let flow ← do
      match rule.completion with
      | .eagerGenerator =>
        modify fun current => { current with yields := [] :: current.yields }
        let completion <- services.executeBody rule.body calleeState
        let afterBody <- get
        let yielded := afterBody.yields.headD []
        modify fun current => { current with yields := current.yields.drop 1 }
        leaveCall
        finishGenerator position rule.qualifiedName state completion yielded
      | .ordinary =>
        let completion <- services.executeBody rule.body calleeState
        leaveCall
        finishFunction position rule state completion
      | .contractOnly =>
        -- Unreachable: taken before `enterCall` above. Kept so the match is total
        -- and fail-closed, rather than relying on that ordering staying true.
        leaveCall
        pure (Flow.ofNormal (<- recursionValue rule) state)
    pure (flow.join deepRaise)

  partial def executeTypedDict (position : Pos)
      (rule : TypedDictConstructionRule) (input : Input)
      (state : AState) : M Flow := do
    match rule.signature.bind {
        positional := input.arguments
        keywords := input.keywords
      } with
    | .error _ =>
      resCase position "call" s!"{rule.name}(...)" "signature" "!TypeError"
      return <- machineRaise position "TypeError" state
    | .ok _ => pure ()
    let hasPositionalMapping := !input.arguments.isEmpty
    let mut delayedRaises : RaisedFlow := {}
    if !input.arguments.isEmpty then
      oblige position "mapping-constructor"
        s!"{rule.name} positional mapping values are widened to the declared field contracts"
      oblige position "shape-contract"
        s!"{rule.name} positional mapping contains only declared keys"
      delayedRaises := (<- machineRaise position "TypeError" state).raised
    let (value, allocated, location) :=
      allocate state position.id (.td rule.name) []
    let mut outputState := allocated
    let mut joinedValues := AbsVal.bot
    let classes := (<- get).classes
    for field in rule.fields do
      let stored <- match input.keywords.find? (·.1 == field.name) with
        | some (_, argument) => do
          if let some annotation := field.ann then
            if !annEntailedDeep 16 classes outputState
                argument annotation then
              oblige position "type-error"
                s!"{rule.name}.{field.name}: value does not satisfy the declared type"
          pure <| match field.ann with
            | some annotation =>
              assumeAnn classes argument annotation
            | none => argument
        | none => do
          if field.required then
            oblige position "key-membership"
              s!"{rule.name} construction misses required key {field.name}"
          pure <| if field.required then
            match field.ann with
            | some annotation =>
              assumeAnn classes anyV annotation
            | none => anyV
          else if hasPositionalMapping then
            anyV.join (V [.tmissing])
          else
            V [.tmissing]
      outputState := outputState.heapSet location (.literalKey field.name) stored
      joinedValues := joinedValues.join (stored.withoutTags [.tmissing])
    for (key, _) in input.keywords do
      if !(rule.fields.any (·.name == key)) then
        oblige position "shape-break"
          s!"{rule.name} construction passes undeclared key {key}"
    outputState :=
      (outputState.heapSet location .dictKeys (typedDictKeys rule.fields))
        |>.heapSet location .dictValues joinedValues
    pure {
      (Flow.ofNormal value outputState) with
      raised := delayedRaises
    }

  partial def executeUserClass (services : Services) (position : Pos)
      (rule : ClassConstructionRule) (input : Input)
      (state : AState) : M Flow := do
    let (objectValue, allocated, location) :=
      allocate state position.id (.obj rule.name) rule.layout
    -- An exception keeps its arguments in `args`, which formatting it formats, e.g. `str(e)`.
    -- They may reach it through `super().__init__`, which the analysis doesn't follow, so the
    -- `.elem` cell, which stands for them, holds any value.
    let isExc := ((← get).classes.getCls? rule.name).any (·.isExc)
    let allocated := if isExc then allocated.heapSet location .elem anyV else allocated
    match rule.initializer with
    | none =>
      match rule.fallbackSignature.bind {
          positional := input.arguments
          keywords := input.keywords
        } with
      | .error _ =>
        resCase position "call" s!"{rule.name}(...)"
          "object.__init__ signature" "!TypeError"
        return <- machineRaise position "TypeError" allocated
      | .ok _ => pure ()
      -- Only an exception class takes arguments here, and the instance doesn't keep them.
      if (input.arguments ++ input.keywords.map (·.2)).any (mayReachUserCode state) then
        obligeSkipped position s!"{rule.name}(..) of an object"
      for field in rule.layout do
        oblige position "init-missing"
          s!"{rule.name}.{field}: class has no __init__"
      pure (Flow.ofNormal objectValue allocated)
    | some initializer =>
      let called <- execute services position (.userCall initializer.call) {
        arguments := objectValue :: input.arguments
        keywords := input.keywords
      } allocated
      let mut result : Flow := { raised := called.raised }
      checkFieldsAfterFailedInit position rule location called.raised
      if let some (initializerResult, initialized) := called.normal then
        let mayReturnNone :=
          Tag.tnone ∈ initializerResult.tags ||
            Tag.tany ∈ initializerResult.tags
        let mayReturnOther :=
          Tag.tany ∈ initializerResult.tags ||
            !(initializerResult.withoutTags [.tnone]).isBot
        if !initializer.requiresNoneReturn || mayReturnNone then
          checkInitializedFields position rule location initialized
          result := {
            result with
            normal := (Flow.ofNormal objectValue initialized).normal
          }
        if initializer.requiresNoneReturn && mayReturnOther then
          resCase position "call" s!"{rule.name}(...)" "__init__ return"
            "!TypeError"
          result := result.join
            (<- machineRaise position "TypeError" initialized)
      pure result

  partial def executeConstruction (services : Services)
      (position : Pos) (rule : ConstructionRule) (input : Input)
      (state : AState) : M Flow := do
    match rule with
    | .builtinException exceptionRule =>
      match exceptionRule.signature.bind {
          positional := input.arguments
          keywords := input.keywords
        } with
      | .error _ =>
        resCase position "call" s!"{exceptionRule.className}(...)"
          "signature" "!TypeError"
        return <- machineRaise position "TypeError" state
      | .ok _ => pure ()
      if (input.arguments ++ input.keywords.map (·.2)).any (mayReachUserCode state) then
        obligeSkipped position s!"{exceptionRule.className}(..) of an object"
      let (value, allocated, location) :=
        allocate state position.id (.obj exceptionRule.className) []
      -- The `.elem` cell stands for the arguments, which `str` and `repr` of the instance format,
      -- e.g. a deeply nested list raises RecursionError there.
      let arguments := AbsVal.joinAll (input.arguments ++ input.keywords.map (·.2))
      let outputState := if arguments.isBot then allocated
        else allocated.heapSet location .elem arguments
      let constructed := Flow.ofNormal value outputState
      -- The five arguments of a Unicode error must have the right types, e.g. `bytes` as the
      -- object of a `UnicodeDecodeError`.
      if exceptionRule.signature.parameters.length == 5 then
        resCase position "call" s!"{exceptionRule.className}(...)" "argument types" "!TypeError"
        return constructed.join (← machineRaise position "TypeError" state)
      pure constructed
    | .typedDict typedDict =>
      executeTypedDict position typedDict input state
    | .userClass userClass =>
      executeUserClass services position userClass input state
    | .unresolved className =>
      oblige position "dispatch-any"
        s!"construction of unresolved class {className}"
      pure (Flow.ofNormal anyV state)

  partial def executeDispatch (services : Services) (position : Pos)
      (rule : ValueDispatchRule) (input : Input)
      (state : AState) : M Flow := do
    let mut result : Flow := {}
    for row in rule.rows do
      resCase position "call" rule.description row.selector
        (dispatchOutcomeText row.outcome)
      match row.outcome with
      | .userCall call =>
        result := result.join
          (<- execute services position (.userCall call) input state)
      | .instanceCall call receiver =>
        result := result.join (<- execute services position (.userCall call)
          { input with arguments := receiver :: input.arguments } state)
      | .construct construction =>
        result := result.join
          (<- execute services position (.construct construction) input state)
      | .deferred detail =>
        oblige position "dispatch-any" s!"call of {detail}"
        result := result.join (Flow.ofNormal anyV state)
      | .typeError =>
        result := result.join (<- machineRaise position "TypeError" state)
      | .inert => pure ()
    pure result
end

-- --------------------------------------------------------------- entry APIs

/-- Invoke a top-level function or an already-resolved user method. Method
    callers prepend the receiver to `arguments`, so both use one rule form.

    CLAIM call-method-through-class: `A.m(a)` runs the method `m` unbound, with the arguments
    given (`fallbackMethodCall` in `Analyzer.lean`).
    CLAIM call-method-through-builtin-type: `str.join(s, xs)` runs as `s.join(xs)` when `s` is a
    `str`, and raises TypeError when it isn't; a class method such as `dict.fromkeys` is an
    opaque call (`fallbackMethodCall` in `Analyzer.lean`).
-/
def invokeUser (services : Services) (position : Pos)
    (qualifiedName : String) (function : FuncDef)
    (arguments : List AbsVal) (keywords : List (String × AbsVal))
    (state : AState) : M Flow :=
  execute services position
    (.userCall (compileUserCallRule qualifiedName function))
    { arguments, keywords } state

def constructBuiltinException (services : Services) (position : Pos)
    (className : String) (state : AState) : M Flow :=
  execute services position
    (.construct (.builtinException (builtinExceptionRule className))) {} state

def constructTypedDict (services : Services) (position : Pos)
    (info : ClassInfo) (arguments : List AbsVal)
    (keywords : List (String × AbsVal)) (state : AState) : M Flow :=
  execute services position
    (.construct (.typedDict (typedDictRule info)))
    { arguments, keywords } state

/--CLAIM call-constructs-instance: calling a class runs `__init__` under its
    own signature and yields an instance.
-/
def constructClass (services : Services) (position : Pos)
    (className : String) (arguments : List AbsVal)
    (keywords : List (String × AbsVal)) (state : AState) : M Flow := do
  execute services position (.construct (<- compileConstructionRule className))
    { arguments, keywords } state

def invokeValue (services : Services) (position : Pos)
    (description : String) (callee : AbsVal)
    (arguments : List AbsVal) (keywords : List (String × AbsVal))
    (state : AState) : M Flow := do
  execute services position
    (.dispatch (<- compileValueDispatchRule description callee))
    { arguments, keywords } state

/-
Current representation boundaries:

* `Param` does not retain positional-only versus positional-or-keyword syntax;
  varargs and keyword-only parameters are rejected by admission.
* A default stores its source expression, not its definition-time value or
  effects, so an omitted default is explicitly widened to `any`.
* Recursive re-entry has only a return annotation. Precise recursive heap
  effects and escaping exceptions require effect/escape contracts.
* Eager generator summaries retain yielded values and exception classes, but
  `Actx.genExc` has no slot for per-exception values or raise-point states and
  cannot represent suspension interleavings.
* A TypedDict positional mapping is conservatively widened to declared fields,
  optional presence, and a possible TypeError; its iterable/mapping protocol
  is not yet executed key by key.
* Builtin exception instances currently retain identity and class only, not
  the concrete `.args` tuple.
-/

end StrataPython.Admission.PyLateV0.RuleDriven.Calls
