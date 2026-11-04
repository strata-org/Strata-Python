/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
Checked loop and comprehension fixpoints for the rule interpreter.

The only recursion below is an ascending lattice iteration. `close` returns when the newly
computed backedge is below the current invariant, or when the run's budget is spent; then the
run is marked (`Actx.budgetSpent`) and its results don't hold.
-/
module

public import StrataPython.Admission.PyLateV0.Transfers.Statements
public import StrataPython.Admission.PyLateV0.Transfers.Iteration

@[expose] public section

namespace StrataPython.Admission.PyLateV0.RuleDriven.Fixpoint

open StrataPython.Admission.PyLateV0
open StrataPython.Admission.PyLateV0.RuleDriven
open StrataPython.Admission.PyLateV0.RuleDriven.Statements

structure BranchFlow where
  truthy : Option AState := none
  falsy  : Option AState := none
  raised : RaisedFlow := {}
deriving Repr, Inhabited

/-- Services that require recursive source evaluation.  Allocation, recency,
    state joins, snapshots, and completion routing remain in this module. -/
structure Services where
  evalExpr : Expr -> AState -> M Flow
  /-- Execute the one-time `iter(value)` protocol.  The normal value is the
      resulting iterator; its `elem` edge is read by the fixpoint. -/
  iterate : Pos -> AbsVal -> AState -> M Flow
  truth : Expr -> AbsVal -> AState -> M TruthFlow
  refine : Expr -> TruthFlow -> M BranchFlow
  bindTarget : Target -> AbsVal -> AState -> M Flow
  executeBody : List Stmt -> AState -> M Completion
  requireHashable : Pos -> AbsVal -> AState -> M Flow
  generatorExceptions : AbsVal -> M (Fset String)

structure WhileSpec where
  position : Pos
  condition : Expr
  body : List Stmt
  elseBody : List Stmt := []
deriving Inhabited

structure ForSpec where
  position : Pos
  target : Target
  iterable : Expr
  body : List Stmt
  elseBody : List Stmt := []
deriving Inhabited

inductive ComprehensionForm
  | list (element : Expr)
  | set (element : Expr)
  | dict (key value : Expr)
  | generator (element : Expr)
deriving Inhabited

def ComprehensionForm.kind : ComprehensionForm -> CompKind
  | .list _ => .clist
  | .set _ => .cset
  | .dict _ _ => .cdict
  | .generator _ => .cgen

structure ComprehensionSpec where
  position : Pos
  form : ComprehensionForm
  target : String
  iterable : Expr
  filters : List Expr := []
deriving Inhabited

inductive IterationSpec
  | whileBody (condition : Expr) (body : List Stmt)
  | forBody (target : Target) (iterator : AbsVal) (body : List Stmt)
  | comprehensionBody
      (position : Pos)
      (form : ComprehensionForm)
      (target : String)
      (source : AbsVal)
      (filters : List Expr)
      (location : Loc)

/-- Adapter for the existing state-only refinement operation.  Truth-protocol
    states remain separate, so effects performed by `__bool__`/`__len__` are
    not collapsed before refinement. -/
def refineTruthWith
    (refineState : Expr -> AState ->
      M (Option AState × Option AState))
    (expression : Expr) (truth : TruthFlow) : M BranchFlow := do
  let mut truthy : Option AState := none
  let mut falsy : Option AState := none
  if let some (_, state) := truth.truthy then
    let (yes, _) <- refineState expression state
    truthy := joinOpt truthy yes
  if let some (_, state) := truth.falsy then
    let (_, no) <- refineState expression state
    falsy := joinOpt falsy no
  pure { truthy, falsy }

def evaluateCondition (services : Services) (condition : Expr)
    (state : AState) : M BranchFlow := do
  let evaluated <- services.evalExpr condition state
  let mut result : BranchFlow := { raised := evaluated.raised }
  match evaluated.normal with
  | none => pure result
  | some (value, postState) =>
    let truth <- services.truth condition value postState
    let refined <- services.refine condition truth
    pure {
      truthy := refined.truthy
      falsy := refined.falsy
      raised := (result.raised.join truth.raised).join refined.raised
    }

structure Step where
  /-- Normal fallthrough and `continue` return to the loop header. -/
  backedge : Option AState := none
  /-- Break, return, and exceptions leave this iteration. -/
  escaped : Completion := {}
  /-- At least one normal comprehension element was produced. -/
  produced : Bool := false
deriving Repr, Inhabited

structure Result where
  invariant : AState
  escaped   : Completion := {}
  produced  : Bool := false
  progressed : Bool := false
  rounds    : Nat := 0
  /-- The first round's step, which starts from the state before the loop. -/
  first     : Option Step := none
deriving Repr, Inhabited

def completionOfRaised (raised : RaisedFlow) : Completion :=
  { raised }

/-- A generator body's exceptions, as `excsAfterGenM` gives them, attributed to the point that
    consumes it --
    which is where they surface, and where two different generators consumed at
    different sites must not share a bucket. -/
def generatorRaisedAt (origin : Pos) (classes : Fset String)
    (state : AState) : RaisedFlow :=
  classes.foldl (fun raised cls =>
    raised.add {
      cls
      value := AbsVal.bot
      state
      origin
    }) {}

def recordGeneratorExceptions (site : NodeId) (raised : RaisedFlow) : M Unit := do
  let classes ← excsAfterGenM (raised.cases.map (·.cls))
  if classes.isEmpty then return
  modify fun context =>
    match context.genExc.find? (·.1 == site) with
    | some _ =>
      { context with genExc := context.genExc.map fun (oldSite, old) =>
          if oldSite == site
          then (oldSite, Fset.union classes old)
          else (oldSite, old) }
    | none => { context with genExc := context.genExc ++ [(site, classes)] }

def definitelyNonempty (value : AbsVal) (state : AState) : Bool :=
  !value.locs.isEmpty &&
    value.locs.all fun location =>
      state.emptinessGet location == .nonempty

/--CLAIM generator-raises-at-consumption: a generator body's exception
    surfaces wherever the generator is resumed, not where it is created: in a loop, a
    builtin that consumes it, `in`, unpacking, `yield from` and `send`. A `StopIteration`, or
    a subclass of it, that escapes the body becomes a `RuntimeError`.
-/
def exhaustGenerators (value : AbsVal) (state : AState) : AState :=
  iteratorExhausted state value

def executeElse (services : Services) (body : List Stmt)
    (state : AState) : M Completion :=
  if body.isEmpty then
    pure (.ofNormal state)
  else
    services.executeBody body state

def whileStep (services : Services) (position : Pos) (condition : Expr)
    (body : List Stmt) (invariant : AState) : M Step := do
  let branch <- evaluateCondition services condition invariant
  let mut escaped := completionOfRaised branch.raised
  let mut backedge : Option AState := none
  if let some bodyState := branch.truthy then
    let bodyResult <- services.executeBody body bodyState
    -- Where a `continue` lands. `consumeLoopBoundary` folds it into the backedge,
    -- so this is the only place the continued state is still separable.
    if let some continuedState := bodyResult.continued then
      snapJoin .continueTarget position continuedState
    let boundary := consumeLoopBoundary bodyResult
    backedge := boundary.backedge
    escaped := escaped.join boundary.escaped
  pure { backedge, escaped }

def iterationElement (state : AState) (source : AbsVal) : AbsVal :=
  { elemOf state source with witness := true }

/-- One round of a `for` loop over `iterator`, from the loop head's state `invariant`. The element
comes from that state: the body may change the collection that a builtin iterator reads, e.g.
`for x in xs: xs.append("s")`. -/
def forStep (services : Services) (position : Pos) (target : Target)
    (iterator : AbsVal) (body : List Stmt)
    (invariant : AState) : M Step := do
  let element := iterationElement invariant iterator
  let bound <- services.bindTarget target element invariant
  let mut escaped := completionOfRaised bound.raised
  let mut backedge : Option AState := none
  match bound.normal with
  | none => pure ()
  | some (_, bodyState) =>
    let bodyResult <- services.executeBody body bodyState
    if let some continuedState := bodyResult.continued then
      snapJoin .continueTarget position continuedState
    let boundary := consumeLoopBoundary bodyResult
    backedge := boundary.backedge
    escaped := escaped.join boundary.escaped
  pure { backedge, escaped }

def compClass : ComprehensionForm -> LocCls
  | .list _ => .list
  | .set _ => .set
  | .dict _ _ => .dict
  | .generator _ => .gen

def appendResult (location : Loc) (cell : CellSelector)
    (value : AbsVal) (state : AState) : AState :=
  state.heapJoin location cell value

def hashThenAppend (services : Services) (position : Pos)
    (location : Loc) (cell : CellSelector) (value : AbsVal)
    (state : AState) : M (Option AState × RaisedFlow) := do
  let hashed <- services.requireHashable position value state
  let normal := hashed.normal.map fun (_, postState) =>
    appendResult location cell value postState
  pure (normal, hashed.raised)

def produceComprehension (services : Services) (position : Pos)
    (form : ComprehensionForm)
    (location : Loc) (state : AState) :
    M (Option AState × RaisedFlow × Bool) := do
  let keyExpr := match form with
    | .list element | .set element | .generator element => element
    | .dict key _ => key
  let key <- services.evalExpr keyExpr state
  let mut raised := key.raised
  match key.normal with
  | none => pure (none, raised, false)
  | some (keyValue, keyState) =>
    match form with
    | .list _ | .generator _ =>
      pure (some (appendResult location .elem keyValue keyState),
        raised, true)
    | .set _ =>
      let (normal, hashRaised) <-
        hashThenAppend services position location .elem keyValue keyState
      pure (normal, raised.join hashRaised, normal.isSome)
    | .dict _ valueExpr =>
      -- CPython evaluates key, then value, then MAP_ADD hashes the key.
      let value <- services.evalExpr valueExpr keyState
      raised := raised.join value.raised
      match value.normal with
      | none => pure (none, raised, false)
      | some (valueValue, valueState) =>
        let hashed <-
          services.requireHashable position keyValue valueState
        raised := raised.join hashed.raised
        let normal := hashed.normal.map fun (_, hashState) =>
          (appendResult location .dictKeys keyValue hashState).heapJoin location .dictValues valueValue
        pure (normal, raised, normal.isSome)

def comprehensionStep (services : Services) (position : Pos)
    (form : ComprehensionForm)
    (target : String) (source : AbsVal) (filters : List Expr)
    (location : Loc) (invariant : AState) : M Step := do
  let element := iterationElement invariant source
  let mut selected : Option AState :=
    if element.isBot && !(Tag.tany ∈ source.tags)
    then none
    else some (invariant.envSet target element)
  let mut skipped : Option AState := none
  let mut raised : RaisedFlow := {}
  for filter in filters do
    match selected with
    | none => pure ()
    | some current =>
      let branch <- evaluateCondition services filter current
      raised := raised.join branch.raised
      selected := branch.truthy
      skipped := joinOpt skipped branch.falsy
  let mut completed := skipped
  let mut produced := false
  if let some current := selected then
    let (normal, producedRaised, didProduce) <-
      produceComprehension services position form location current
    completed := joinOpt completed normal
    raised := raised.join producedRaised
    produced := didProduce
  pure {
    backedge := completed
    escaped := completionOfRaised raised
    produced
  }

def executeIteration (services : Services) (position : Pos)
    (spec : IterationSpec) (invariant : AState) : M Step :=
  match spec with
  | .whileBody condition body =>
    whileStep services position condition body invariant
  | .forBody target iterator body =>
    forStep services position target iterator body invariant
  | .comprehensionBody position form target source filters location =>
    comprehensionStep services position form target source filters
      location invariant

/-- Least ascending post-fixpoint for a closed iteration specification, or the invariant so
    far when the run's budget is spent. `rounds` is diagnostic only. -/
partial def close (services : Services) (position : Pos)
    (spec : IterationSpec)
    (invariant : AState) (escaped : Completion := {})
    (produced : Bool := false) (progressed : Bool := false)
    (rounds : Nat := 0) (first : Option Step := none) : M Result := do
  -- Out of budget: the run is marked, and this invariant is not a fixpoint.
  if !(← spendOn invariant) then
    return { invariant, escaped, produced, progressed, rounds, first }
  -- The loop head is the widening point, and now has a name: every round's
  -- invariant is recorded against it rather than against the enclosing line,
  -- which is what used to overwrite the statement's own snapshot.
  snapJoin .loopHead position invariant
  let step <- executeIteration services position spec invariant
  let first := if rounds == 0 then some step else first
  let escaped := escaped.join step.escaped
  let produced := produced || step.produced
  let progressed := progressed || step.backedge.isSome
  let next := match step.backedge with
    | none => invariant
    | some backedge => invariant.join backedge
  if next.le invariant then
    pure { invariant, escaped, produced, progressed, rounds := rounds + 1, first }
  else
    close services position spec next escaped produced progressed (rounds + 1) first

/-- Python `while`: only normal body completion and `continue` form the
    backedge; `break` exits without running `else`; only false-condition
    exhaustion runs `else`.

    CLAIM loop-fixpoint-widens: a variable assigned different types across
    iterations holds their join after the loop.
-/
def whileFixpoint (services : Services) (spec : WhileSpec)
    (state : AState) : M Completion := do
  let iteration := IterationSpec.whileBody spec.condition spec.body
  let fixed <- close services spec.position iteration state
  let exhaustion <-
    evaluateCondition services spec.condition fixed.invariant
  let mut result :=
    fixed.escaped.join (completionOfRaised exhaustion.raised)
  -- Where a `break` lands. `fixed.escaped` is exactly the completion the loop
  -- body escaped with, so this is the break target and nothing else.
  if let some escapedState := fixed.escaped.normal then
    snapJoin .breakTarget spec.position escapedState
  if let some exhaustedState := exhaustion.falsy then
    result := result.join
      (← executeElse services spec.elseBody exhaustedState)
  -- Normal fall-through past the loop, after `else` if there is one.
  if let some exitState := result.normal then
    snapJoin .loopExit spec.position exitState
  pure result

/-- A loop over a builtin value walks the value itself, with no iterator object to mark when
its keys change. So the loop gets a probe iterator over its source, at its own position, for
the time the loop runs. Its site is synthetic, so it is distinct from every allocation. -/
def probeLoc (position : Pos) : Loc := ⟨position.id.synth 0, .gen, true⟩

def addProbe (position : Pos) (source : AbsVal) (state : AState) : AState :=
  (state.heapDel (probeLoc position) .keysChanged).heapSet (probeLoc position) .iteratorSource source

def dropProbe (position : Pos) (state : AState) : AState :=
  (state.heapDel (probeLoc position) .keysChanged).heapDel (probeLoc position) .iteratorSource

/-- The obligation kind of the RuntimeError that a loop's next step may raise because the dict
    or set it walks changes its keys: `keys-changed` if CPython certainly raises it whenever it
    runs the loop, `keys-maybe-changed` if it may. It is certain when the loop runs its body at
    least once (`hasElement`), its body can't yield (`mayYield`: the consumer of a generator may
    stop it there, before the next step), and the body's first run, from `entry`, goes on to the
    next step on every path, with the number of keys certainly changed
    (`AState.keysCertainlyDiffer`). -/
def loopKeysChangedKind (position : Pos) (hasElement mayYield : Bool) (entry : AState)
    (fixed : Result) (iterator : AbsVal) : Option String :=
  -- The collections that the loop walks: its probe's source, through views.
  let walked := (entry.heapGet (probeLoc position) .iteratorSource).locs.flatMap
    fun l => if AState.keyedCollection l then [l] else (entry.heapGet l .dictViewSource).locs
  let certain := hasElement && !mayYield && !walked.isEmpty && match fixed.first with
    | some { backedge := some after, escaped, .. } =>
      escaped.isEmpty && walked.all (AState.keysCertainlyDiffer entry after)
    | _ => false
  if certain then some "keys-changed"
  else if fixed.invariant.keysMayHaveChanged iterator then some "keys-maybe-changed"
  else none

/-- The loop's iterator together with its probe. -/
def withProbe (position : Pos) (iterator : AbsVal) : AbsVal :=
  { iterator with locs := probeLoc position :: iterator.locs }

/-- Python `for`: iterable evaluation precedes target binding, binding
    failures retain their exact state, and generator-body summaries surface
    at the stabilized iteration state. -/
def forFixpoint (services : Services) (spec : ForSpec)
    (state : AState) : M Completion := do
  let source <- services.evalExpr spec.iterable state
  let mut result := completionOfRaised source.raised
  match source.normal with
  | none => pure result
  | some (sourceValue, sourceState) =>
    let iterator <- services.iterate spec.position sourceValue sourceState
    -- Whether getting the iterator finished normally here, which the admission pass reads.
    resFinished spec.position iterator.hasNormal
    result := result.join (completionOfRaised iterator.raised)
    match iterator.normal with
    | none => pure result
    | some (iteratorValue, iteratorState) =>
      let definitelyHasElement :=
        definitelyNonempty iteratorValue iteratorState
      -- In the body and after a `break`, the iterator may have more elements; it has run out
      -- only where the loop ends without a `break`.
      let iterState := iteratorStepped iteratorState iteratorValue
      let element := iterationElement iterState iteratorValue
      -- The loop takes its elements from the iterator's summary; a user iterator's `__next__`
      -- doesn't run.
      if iteratorValue.tags.any (fun | .tobj _ => true | _ => false) then
        obligeSkipped spec.position "a for loop over a user iterator"
      let iterState := addProbe spec.position iteratorValue iterState
      let generatorClasses <-
        services.generatorExceptions iteratorValue
      if element.isBot && !(Tag.tany ∈ iteratorValue.tags) then
        result := result.join
          (completionOfRaised
            (generatorRaisedAt spec.position generatorClasses iterState))
        result := result.join
          (← executeElse services spec.elseBody (exhaustGenerators iteratorValue iterState))
        pure (mapStates result (dropProbe spec.position))
      else
        let iteration :=
          IterationSpec.forBody spec.target iteratorValue spec.body
        let yieldsBefore := ((← get).yields.headD []).length
        let fixed <-
          close services spec.position iteration iterState
        let mayYield := ((← get).yields.headD []).length != yieldsBefore
        result := result.join fixed.escaped
        let probed := withProbe spec.position iteratorValue
        result := result.join (completionOfRaised
          (← Iteration.keysChangedRaise spec.position probed fixed.invariant
            (loopKeysChangedKind spec.position definitelyHasElement mayYield iterState fixed probed)).raised)
        result := result.join
          (completionOfRaised
            (generatorRaisedAt spec.position generatorClasses fixed.invariant))
        if !definitelyHasElement || fixed.progressed then
          result := result.join
            (← executeElse services spec.elseBody
              (exhaustGenerators iteratorValue fixed.invariant))
        pure (mapStates result (dropProbe spec.position))

/-- One-generator list/set/dict/generator comprehension.  The result object
    is allocated before iteration, so repeated allocations in element
    expressions are folded through the ordinary recency abstraction.

    CLAIM comprehension-scope: a comprehension's target is scoped to it and
    does not leak; a failing element leaves the enclosing assignment untouched.
-/
def comprehension (services : Services) (spec : ComprehensionSpec)
    (state : AState) : M Flow := do
  let source <- services.evalExpr spec.iterable state
  match source.normal with
  | none => pure { raised := source.raised }
  | some (sourceValue, sourceState) =>
    let iterator <- services.iterate spec.position sourceValue sourceState
    -- Whether getting the iterator finished normally here, which the admission pass reads.
    resFinished spec.position iterator.hasNormal
    let immediateRaised := source.raised.join iterator.raised
    match iterator.normal with
    | none => pure { raised := immediateRaised }
    | some (iteratorValue, iteratorState) =>
      -- As in a for loop, a user iterator's `__next__` doesn't run.
      if iteratorValue.tags.any (fun | .tobj _ => true | _ => false) then
        obligeSkipped spec.position "a comprehension over a user iterator"
      let saved := iteratorState.envGet spec.target
      let definitelyHasElement :=
        definitelyNonempty iteratorValue iteratorState
      let cls := compClass spec.form
      let (resultValue, allocated, location) :=
        allocate iteratorState spec.position.id cls []
      let allocated := addProbe spec.position iteratorValue allocated
      -- In the body, the iterator may have more elements.
      let allocated := iteratorStepped allocated iteratorValue
      let iteration := IterationSpec.comprehensionBody
        spec.position spec.form spec.target iteratorValue spec.filters
          location
      -- A generator expression's body runs in a scope of its own; its first iterable, above,
      -- runs in the enclosing one.
      let genexp := spec.form matches .generator _
      if genexp then
        modify fun c => { c with genexpFrames := c.localScopes.length :: c.genexpFrames }
      let fixed <-
        close services spec.position iteration allocated
      if genexp then
        modify fun c => { c with genexpFrames := c.genexpFrames.drop 1 }
      let generatorClasses <-
        services.generatorExceptions iteratorValue
      let iterationRaised := fixed.escaped.raised.join
        (generatorRaisedAt spec.position generatorClasses fixed.invariant)
      let probed := withProbe spec.position iteratorValue
      let iterationRaised := iterationRaised.join
        (← Iteration.keysChangedRaise spec.position probed fixed.invariant
          (loopKeysChangedKind spec.position definitelyHasElement
            (spec.form matches .generator _) allocated fixed probed)).raised
      let iterationRaised := mapRaisedStates iterationRaised (dropProbe spec.position)
      let mut finalState := (dropProbe spec.position fixed.invariant).envSet spec.target saved
      if spec.filters.isEmpty && fixed.produced &&
          definitelyHasElement &&
          (spec.form.kind != .cgen || iterationRaised.cases.isEmpty) then
        finalState := strongEmptinessUpdate finalState location .nonempty
      else if fixed.produced then
        -- The result may hold elements: it was allocated empty.
        finalState := strongEmptinessUpdate finalState location .top
      finalState := exhaustGenerators iteratorValue finalState
      match spec.form with
      | .generator _ =>
        obligeKeysStable spec.position iteratorValue
        recordGeneratorExceptions spec.position.id iterationRaised
        oblige spec.position "special-method"
          "generator expression analyzed eagerly: suspension interleaving asserted away"
        pure {
          normal := some (resultValue, finalState)
          raised := immediateRaised
        }
      | .list _ | .set _ | .dict _ _ =>
        let canComplete := !definitelyHasElement || fixed.progressed
        pure {
          normal :=
            if canComplete then some (resultValue, finalState) else none
          raised := immediateRaised.join iterationRaised
        }

end StrataPython.Admission.PyLateV0.RuleDriven.Fixpoint
