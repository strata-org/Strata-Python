/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
The analysis machine: the write-only logs (residual table,
obligations, per-line snapshots, 4c handler tables), the analysis
context and its state monad, the policy-aware machine-raise helper,
name reading, annotation assume/assert, generator exception plumbing,
and the opaque-call havoc.
-/
module

public import Std.Data.HashMap
public import StrataPython.Admission.PyLateV0.Syntax.ClassTable
public import StrataPython.Admission.PyLateV0.Cells.Hashability
public import StrataPython.Admission.PyLateV0.Cells.Formatting
public import StrataPython.Admission.PyLateV0.Tables.MethodInventory
public import StrataPython.Admission.PyLateV0.Engine.Policy
public import StrataPython.Admission.PyLateV0.Engine.Exc
public import StrataPython.Admission.PyLateV0.Engine.Update
public import StrataPython.Admission.PyLateV0.Tables.ShapePolicy
public import StrataPython.Admission.PyLateV0.Tables.BuiltinOutcomes

@[expose] public section

namespace StrataPython.Admission.PyLateV0

/-- Per-invocation slice of a residual: the rows contributed under one
    inlined call chain, so the render can show each particular
    invocation while the global table keeps the join. -/
structure CtxSlice where
  /-- The call chain, as `ctxLabel` renders it, e.g. "g:12 > h:5". Two calls on one line have
      one label but two slices. -/
  label  : String := "module"
  cases  : List (String × String) := []
  errors : Fset String := []
  result : AbsVal := AbsVal.bot
  /-- Whether an evaluation of the site's expression in this context finished, and whether one
      of them finished normally. A builtin call can record its dispatch row and then fail on an
      argument, so a row doesn't show that the call returned. -/
  evaluated : Bool := false
  normal : Bool := false
  /-- The slice's position among the residual's slices, in the order they were made. -/
  ord : Nat := 0
deriving Repr, Inhabited

structure Residual where
  line    : Nat
  col     : Nat
  kind    : String
  desc    : String
  expr    : String := ""
  ord     : Nat := 0
  result  : AbsVal := AbsVal.bot
  /-- The state at the site, joined per call context (keyed by the digest of its call sites),
      so that the joins stay within one context's allocation sites (`NodeId.inFrames`). -/
  atSts   : Std.HashMap UInt64 (Nat × AState) := {}
  cases   : List (String × String) := []
  /-- Protocol steps executed while evaluating this site: an argument
      conversion, an iterator acquisition, a hook call. They are not dispatch
      alternatives of the site and must not change its devirtualization. -/
  steps   : List (String × String × String) := []
  errors  : Fset String := []
  updates : Fset String := []
  /-- Whether this site's own operation ran on some path. A site claimed by
      `resSite` whose operand raised first is never reached, and reporting it
      as raising would blame it for a failure it did not produce. -/
  reached : Bool := false
  /-- The slices, keyed by the digest of the call chain's call sites (`ctxKey`). A run may
      have many contexts, e.g. one per call path through a recursion, so this is a map. -/
  perCtx  : Std.HashMap String CtxSlice := {}
deriving Inhabited

/-- `r` with the slice of the context `key` (labelled `label`) updated by `f`. -/
def Residual.updateSlice (r : Residual) (key label : String) (f : CtxSlice → CtxSlice) :
    Residual :=
  match r.perCtx[key]? with
  | some slice => { r with perCtx := r.perCtx.insert key (f slice) }
  | none => { r with perCtx := r.perCtx.insert key (f { label, ord := r.perCtx.size }) }

/-- `m` with the residual at `id` updated by `f`, if there is one. The residual leaves the map
before `f` runs, so that `f` owns it and its per-context slices instead of copying them. -/
def modifyResidual (m : Std.HashMap NodeId Residual) (id : NodeId) (f : Residual → Residual) :
    Std.HashMap NodeId Residual :=
  match m[id]? with
  | some r => (m.erase id).insert id (f r)
  | none => m

/-- The slices of `r`, in the order they were made. -/
def Residual.slices (r : Residual) : List CtxSlice :=
  (r.perCtx.toList.map (·.2)).mergeSort (·.ord ≤ ·.ord)

/-- The state at the site, joined over its call contexts, without call sites
    (`AState.withoutFrames`). -/
def Residual.atSt (r : Residual) : Option AState :=
  let ordered := (r.atSts.toList.map (·.2)).mergeSort (·.1 ≤ ·.1)
  ordered.foldl (init := none) fun acc (_, st) =>
    let st := st.withoutFrames
    some (match acc with | some prev => prev.join st | none => st)

structure Oblig where
  line   : Nat
  col    : Nat
  node   : NodeId
  kind   : String
  detail : String
deriving Repr, Inhabited

structure MachineRaiseSite where
  node : NodeId
  line : Nat
  col  : Nat
  exc  : String
  mode : RMode
deriving Repr, Inhabited

/-- The annotation nodes that each root function's parameters may cost (`Actx.materializeBudget`). -/
def materializeCap : Nat := 1000

/-- The charged steps a run may take by default (`Actx.budget`, `stepCost`): about 1.5 times the
656427 of the corpus program that takes the most,
`StrataPython/Admission/PyLateV0/corpus/generated/comp.py`. A run that spends it gives
`budget_spent`, which leaves every rule unchecked. A step costs more on a larger state, but the
budget bounds the number of charged steps, not the time: a step doesn't count every cost of its
work, e.g. the size of the values that it works on, such as a value that may be any of a thousand
dicts. Measured without the log (`--status-only`), comp.py's run takes 9 s, and comp.py's functions
and their calls five times over spend the budget in 18 s. A step also costs one more per `frameUnit`
frames of the call stack (`spendOn`), so a chain of 4000 nested calls spends the budget in
about 10 s. A step that works on several objects, e.g. a pop from a value that may be one of many
dicts, goes over the state once for each of them, so it costs one more per `stateUnit` cells and
names for each object beyond the first (`spendPasses`).

The trade-off: a module larger than about 1.5 times comp.py, e.g. comp.py's functions and their
calls twice, spends the budget, so every rule is unchecked for it. A larger budget would check
such modules, at the cost of a longer worst case. -/
def defaultBudget : Nat := 1000000

structure Actx where
  classes     : ClassTable := []
  funcs       : List (String × FuncDef) := []
  glb         : List (String × AbsVal) := []
  /-- The residual of each site. It is a hash map, as are the indexes of the obligations and
      of the machine raises, because the analysis records into a site's row many times; a
      search of a list at each record would take time quadratic in the program's size.
      `Actx.residuals` gives the rows in the order the sites were first recorded
      (`Residual.ord`). -/
  residualMap : Std.HashMap NodeId Residual := {}
  /-- The classes of the exceptions that some residual row reports (`verifyReported`). -/
  reportedErrors : Std.HashSet String := {}
  /-- The obligations in the order they were filed, and their keys, so that filing one twice
      is found without a search. -/
  obligationList : Array Oblig := #[]
  obligationKeys : Std.HashSet (NodeId × String × String) := {}
  /-- The machine raise sites in the order they were first recorded, and the index of each
      (site, class) in that array. -/
  machineRaiseList : Array MachineRaiseSite := #[]
  machineRaiseIndex : Std.HashMap (NodeId × String) Nat := {}
  /-- The classes of the machine raise sites. -/
  machineRaisedClasses : Std.HashSet String := {}
  /-- Entry snapshots, keyed by `Addr` -- program point plus call context -- and
      carrying the `Pos` they were taken at so the per-line view can be derived
      from them.

      The context has to be in the key. This map lives in the analysis context
      rather than being threaded like `AState`, and the analysis is
      context-sensitive by inlining, so one syntactic node is reached once per call
      chain. Keying on the point alone would join every context that reaches a
      node, which is what lets a value from one call path appear on another.

      A `HashMap` rather than a list: `snap` runs once per statement execution and
      each entry carries an `AState` per cell, so a linear structure cost O(L^2)
      states for an L-line file and dominated the analysis on a large one. -/
  states      : Std.HashMap Addr (Pos × AState) := {}
  callStack   : List String := []
  localScopes : List (Fset String) := []
  /-- The lengths of `localScopes` at which a generator expression's body runs, one per body that
      is running. CPython runs that body in a scope of its own, so a local of the function that
      the body reads is a free variable there. -/
  genexpFrames : List Nat := []
  handling    : List (Fset String) := []
  /-- The names of the functions and methods that the run analysed. Only membership is read, so
      the set's order reaches no output. -/
  called      : Std.HashSet String := {}
  yields      : List (List AbsVal) := []
  genExc      : List (NodeId × Fset String) := []
  ordCtr      : Nat := 0
  policy      : Policy := Policy.strict
  -- 4c handler match tables: try node -> line -> (exc class, caught-by
  -- clause name and line, or none = propagates)
  handlerTables : List (NodeId × Nat × List (String × Option (String × Nat))) := []
  -- dispatch-resolution memos: the class table is fixed for the run, so
  -- resolution is a pure function of its key and the caches are sound
  resolveCache : Std.HashMap (String × String) (Option (String × FuncDef)) := {}
  excMroCache  : Std.HashMap String (List String) := {}
  closureCache : Std.HashMap String (List String) := {}
  -- invocation labels: callee:callSiteLine per inlined frame, so two
  -- calls to the same helper are distinct contexts (callStack cannot
  -- serve: it carries names only and collapses them)
  ctxStack : List String := []
  /-- Call sites as node paths, innermost first, each paired with the digest of
      the stack up to and including it, so entering a call is a cons and leaving is
      a `drop 1` with no digest recomputation either way.

      This is what `Addr` reads to tell `foo > bar > x` from
      `foo > qux > bar > x`. `ctxStack` alongside it is the rendered form the
      output uses. -/
  ctxFrames : List (NodeId × UInt64) := []
  /-- Exception classes that an enclosing `try` in the program being analysed
      would catch, innermost last. The abort policy consults it so a machine
      raise the program handles is modelled rather than pruned: aborting a
      caught exception would kill a handler the source clearly relies on. -/
  activeHandlers : List (Fset String) := []
  /-- The charged steps the run may still take: each statement, each subterm that a rule
      evaluates (e.g. each element of a literal), each round of a loop's fixpoint and each call of
      a user function costs `stepCost` of the state it runs on. It is a budget, not a proved bound.
      Once it is spent, the run analyses nothing more, and its results don't hold
      (`budgetSpent`). It bounds the charged steps, not the time (`defaultBudget`). -/
  budget : Nat := defaultBudget
  /-- Whether the run ran out of budget. -/
  budgetSpent : Bool := false
  /-- The number of obligations that the run had filed when it started its current root function
      (`runProgram`), and 0 before it starts the first one. These obligations come from the parts
      of the run that it finished: the module's statements, and the root functions before the
      current one. -/
  finishedObligations : Nat := 0
  /-- Whether the run keeps the states at its points (`states`, `Residual.atSts`), which the
      log renders. The admission pass reads only which points have a state, so it doesn't keep
      them: the states take memory and time that grow with the module. The analysis's results
      don't depend on it. -/
  keepStates : Bool := true
  /-- The steps the run took. -/
  steps : Nat := 0
  /-- The annotation nodes that `materializeAnn` may still visit for the current root
      function's parameters: each costs one, e.g. a bare `list` costs 3. Building a value
      costs time that grows with the state, so a recursive class's tree of objects spends
      this cap, not the steps: then the run's budget counts as spent. -/
  materializeBudget : Nat := materializeCap
deriving Inhabited

/-- The analysis's monad. A function reads the fields of the context that it needs, e.g.
`(← get).classes`, rather than holding the whole context while it updates it: an update of a
context that something still holds copies the context's logs, e.g. its residuals and obligations,
so that a step would take time that grows with the run. -/
abbrev M := StateM Actx

/-- Whether a read of an unbound local of the running function raises `UnboundLocalError`, as it
    does in the function's own scope and in a list, set or dict comprehension, which CPython 3.12
    inlines. In a generator expression's body, the local is a free variable of the generator's
    scope, and the read raises `NameError`. -/
def Actx.unboundLocalRaisesUnboundLocalError (c : Actx) : Bool :=
  !c.genexpFrames.contains c.localScopes.length

/-- The residual rows, in the order their sites were first recorded. -/
def Actx.residuals (c : Actx) : List (NodeId × Residual) :=
  c.residualMap.toList.mergeSort fun a b => a.2.ord ≤ b.2.ord

/-- The obligations, in the order they were filed. -/
def Actx.obligations (c : Actx) : List Oblig := c.obligationList.toList

/-- The machine raise sites, in the order they were first recorded. -/
def Actx.machineRaises (c : Actx) : List MachineRaiseSite := c.machineRaiseList.toList

/-- The current inlined call chain, outermost first; the module level is
    "module". Labels the per-invocation residual slices. -/
def ctxLabel (c : Actx) : String :=
  if c.ctxStack.isEmpty then "module"
  else " > ".intercalate c.ctxStack.reverse

/-- The digest of the current frame stack. -/
def ctxDigest (c : Actx) : UInt64 :=
  (c.ctxFrames.head?.map (·.2)).getD (mixHash 13 17)

/-- The key of the current context's slices: the call path (`ctxFrames`), so that two calls on
    one line are two contexts. -/
def ctxKey (c : Actx) : String :=
  toString (ctxDigest c)

/-- The address of a program point in the current call context. O(1). -/
def addrAt (c : Actx) (pp : PP) : Addr :=
  { digest := mixHash (ctxDigest c) (hash pp)
    point := pp
    frames := c.ctxFrames.map (·.1) }


/-- Spend one value of the materialization cap. `false` when there is none left, which marks the
run as out of budget. -/
def spendMaterialize : M Bool := do
  let c ← get
  if c.materializeBudget == 0 then
    set { c with budgetSpent := true, budget := 0 }
    pure false
  else
    set { c with materializeBudget := c.materializeBudget - 1 }
    pure true

/-- The cells and names in a state, in units of `stateUnit`: what one step on it costs beyond
the first. The work of a step grows with the state it reads, joins and copies, and the state
grows with the module, e.g. every call of a module-level function leaves its objects. -/
def stateUnit : Nat := 64

/-- The steps that a step on `st` costs: one, and one more per `stateUnit` cells and names. -/
def stepCost (st : AState) : Nat :=
  1 + (st.heap.size + st.env.size) / stateUnit

/-- The frames of the call stack that one more step pays for. A step's work also grows with the
depth of the calls: each address that the step makes names every frame below it. -/
def frameUnit : Nat := 64

/-- The exception classes that one more step pays for. A step that may raise any of the program's
exception classes, e.g. a call of code that the analysis doesn't follow, does its work for each
class. -/
def classUnit : Nat := 64

/-- Spend the steps of one step on `st` (`stepCost`), and one more per `frameUnit` frames of the
call stack. `false` when the budget can't pay for them, which marks the run. -/
def spendOn (st : AState) : M Bool := do
  let c ← get
  let cost := stepCost st + c.callStack.length / frameUnit
  if c.budget < cost then
    set { c with budgetSpent := true, budget := 0 }
    pure false
  else
    set { c with budget := c.budget - cost, steps := c.steps + cost }
    pure true

/-- Spend `cost` steps more for the step in hand, which `spendOn` paid for once. `false` when the
budget can't pay for them, which marks the run: the caller then skips that work, as a caller of
`spendOn` skips its step, since nothing of a part in which the budget ran out counts. -/
def spendSteps (cost : Nat) : M Bool := do
  if cost == 0 then return true
  let c ← get
  if c.budget < cost then
    set { c with budgetSpent := true, budget := 0 }
    pure false
  else
    set { c with budget := c.budget - cost, steps := c.steps + cost }
    pure true

/-- Spend the steps of `n` passes of a step's work over `st`, beyond the first one, which `spendOn`
paid for (`spendSteps`). An operation on a value that may be one of `n` objects, e.g. a pop from a
value that may be any of `n` dicts, does its work once for each object, and that work may scan the
whole state, e.g. for the iterators that a change of the dict's keys affects
(`AState.markKeysChanged`). So each pass beyond the first costs one step per `stateUnit` cells and
names of `st`. -/
def spendPasses (st : AState) (n : Nat) : M Bool :=
  spendSteps ((n - 1) * ((st.heap.size + st.env.size) / stateUnit))

/-- `spendPasses` for an operation on each location of `v`. -/
def spendLocations (st : AState) (v : AbsVal) : M Bool :=
  spendPasses st v.locs.length

/-- The number of classes whose instances `v` may be. -/
def classCount (v : AbsVal) : Nat :=
  v.tags.foldl (fun n tag => match tag with | .tobj _ => n + 1 | _ => n) 0

/-- `spendPasses` for an operation that does its work once for each class whose instances `v` may
be, e.g. an attribute read, which looks the name up in each class and joins its result with the
others. -/
def spendClasses (st : AState) (v : AbsVal) : M Bool :=
  spendPasses st (classCount v)

/-- `spendPasses` for an operation that does its work once for each pair of classes whose
instances `left` and `right` may be, e.g. a comparison, which looks for the dunders of each pair. -/
def spendClassPairs (st : AState) (left right : AbsVal) : M Bool :=
  spendPasses st (max 1 (classCount left) * max 1 (classCount right))

/-- File an obligation. Two obligations of one kind at one node are distinct when their
details differ, e.g. two fields of a class that `__init__` leaves unset. -/
def oblige (p : Pos) (kind detail : String) : M Unit :=
  modify fun c =>
    if c.obligationKeys.contains (p.id, kind, detail) then c
    else { c with
      obligationList := c.obligationList.push ⟨p.line, p.col, p.id, kind, detail⟩
      obligationKeys := c.obligationKeys.insert (p.id, kind, detail) }

/-- Whether one object may have both location classes: the same class, two dicts (a TypedDict is
a dict), or a user class with anything, since a class may derive from it and from the other.
Two different builtin classes can't share an object: CPython refuses `class X(dict, set)`. -/
def mayBeSameObject (a b : LocCls) : Bool :=
  let dictish := fun (c : LocCls) => match c with
    | .dict | .td _ => true
    | _ => false
  let isObj := fun (c : LocCls) => match c with
    | .obj _ => true
    | _ => false
  a == b || isObj a || isObj b || (dictish a && dictish b)

/-- The cells of `st`, grouped by their location, each group in order of the cells' names with an
`elem` summary last. -/
def cellsByLoc (st : AState) : Std.HashMap Loc (Array (CellSelector × AbsVal)) :=
  let key := fun (f : CellSelector) => (f == .elem, f.render)
  let grouped := st.heap.fold (init := ({} : Std.HashMap Loc (Array (CellSelector × AbsVal))))
    fun m (l, f) v => m.insert l ((m.getD l #[]).push (f, v))
  grouped.map fun _ cells => cells.qsort fun a b =>
    let (x, y) := (key a.1, key b.1)
    (!x.1 && y.1) || (x.1 == y.1 && x.2 < y.2)

/-- The pairs of access paths, from the named `roots`, to two different locations of `st` that
may be the same object (`mayBeSameObject`): the first `keep` of them, and whether there are more.
Each location is named by the first path found, breadth first, with each location's cells in
order of their names and an `elem` summary last, so that a tuple's objects are named by their
slots. -/
def aliasPairs (st : AState) (roots : List (String × AbsVal)) (keep : Nat := 3) :
    Array (String × String) × Bool := Id.run do
  let cells := cellsByLoc st
  let mut seen : Std.HashSet Loc := {}
  let mut found : Array (String × Loc) := #[]
  let mut frontier : Array (String × Loc) := (roots.flatMap fun (n, v) => v.locs.map (n, ·)).toArray
  -- Each round adds at least one location or ends, so these rounds are enough.
  for _ in [0:st.heap.size + roots.length + 1] do
    if frontier.isEmpty then break
    let mut next : Array (String × Loc) := #[]
    for (path, l) in frontier do
      if seen.contains l then continue
      seen := seen.insert l
      found := found.push (path, l)
      for (f, v) in cells.getD l #[] do
        for child in v.locs do
          next := next.push (s!"{path}.{f.render}", child)
    frontier := next
  -- Out of rounds: no pair is ruled out.
  if !frontier.isEmpty then return (#[("the parameters", "every object they reach")], false)
  let mut shown : Array (String × String) := #[]
  for i in [0:found.size] do
    for j in [i + 1:found.size] do
      if let (some (p, a), some (q, b)) := (found[i]?, found[j]?) then
        if mayBeSameObject a.cls b.cls then
          if shown.size == keep then return (shown, true)
          shown := shown.push (p, q)
  return (shown, false)

/-- The class a value of this tag has, if CPython lets a program subclass it. A subclass may
override any method, so a value of one is not modelled by its base's rules. `bool`, `None`,
`range`, generators, functions and `NotImplemented` can't be subclassed. -/
def subclassableClass : Tag → Option String
  | .tobj c => some c
  | .tint => some "int" | .tfloat => some "float" | .tcomplex => some "complex"
  | .tstr => some "str" | .tbytes => some "bytes" | .tlist => some "list"
  | .tdict => some "dict" | .tset => some "set" | .ttuple => some "tuple"
  | _ => none

/-- The subclassable classes of the `roots` and of every value they reach in `st`. Each round
adds at least one location or ends; if the rounds ran out, the answer is `["any class"]`. -/
def exactClassesReached (st : AState) (roots : List AbsVal) : List String := Id.run do
  let mut seen : Std.HashSet Loc := {}
  let mut out : List String := []
  for v in roots do
    out := out ++ v.tags.filterMap subclassableClass
  let cells := cellsByLoc st
  let mut frontier : Array Loc := (roots.flatMap (·.locs)).toArray
  for _ in [0:st.heap.size + roots.length + 1] do
    if frontier.isEmpty then break
    let mut next : Array Loc := #[]
    for l in frontier do
      if seen.contains l then continue
      seen := seen.insert l
      for (_, v) in cells.getD l #[] do
        out := out ++ v.tags.filterMap subclassableClass
        next := next ++ v.locs.toArray
    frontier := next
  if !frontier.isEmpty then return ["any class"]
  return out.eraseDups.mergeSort (· ≤ ·)

/-- The obligation of an iterator over a dict or set made outside a `for` loop or a
comprehension, e.g. by `iter(d)` or a generator expression. Only those loops check that the keys
don't change while they run, so here the keys must not change while the iterator is live. -/
def obligeKeysStable (p : Pos) (source : AbsVal) : M Unit := do
  let keyed : List Tag := [.tdict, .tset, .tdictkeys, .tdictitems, .tdictvalues]
  if source.tags.any keyed.contains then
    oblige p "iteration-keys"
      "an iterator over a dict or set: its keys must not change while the iterator is live"

/-- Whether a value may be an object of a user class, or unknown: a protocol on it may run the
program's own methods. An instance of a builtin exception class counts only if it is a
`KeyError` or a `StopIteration`, whose argument may be the missing key or a generator's return
value. The analysis checks the arguments that the program gives any other builtin exception
where it builds it. -/
def mayRunUserCode (v : AbsVal) : Bool :=
  v.tags.any fun
    | .tobj c => ["KeyError", "StopIteration"].contains c || !builtinExcs.contains c
    | .tany => true
    | _ => false

/-- Whether a builtin container value may hold, at any depth, a value on which `mayRunUserCode`
holds. Formatting or ordering a container runs the protocol of each element, which the analysis
doesn't follow, e.g. `str([s])` runs `s.__repr__`. The walk doesn't enter objects: CPython
reaches their attributes only through their own methods. A container tag with no location
holds unknown elements, so it counts too. -/
def containerHoldsUserCode (st : AState) (v : AbsVal) : Bool := Id.run do
  let isContainer (l : Loc) : Bool := match l.cls with | .obj _ => false | _ => true
  let containerTags : List Tag :=
    [.tlist, .tdict, .tdictkeys, .tdictitems, .tdictvalues, .tset, .ttuple]
  if v.tags.any fun t => containerTags.contains t && !v.locs.any (·.cls.tag == t) then
    return true
  let mut seen : Fset Loc := v.locs.filter isContainer
  let mut frontier := seen
  -- Each round adds at least one location, and the heap has at most its size of them.
  for _ in [0:st.heap.size] do
    if frontier.isEmpty then break
    let mut next : Fset Loc := []
    for (key, value) in st.heap.toList do
      if key.1 ∈ frontier then
        if mayRunUserCode value then return true
        for l in value.locs do
          if isContainer l && !(l ∈ seen) then
            next := l :: next
            seen := l :: seen
    frontier := next
  return false

/-- Whether `v`, or a value that `v` holds at any depth, may be of unknown type. The walk enters
only the locations that `follows` accepts, e.g. tuples, and reads all their cells. A tag in
`unlocated` that a value has without a location of that tag, e.g. a tuple of unknown elements,
may hold anything. -/
def reachesAny (st : AState) (follows : Loc → Bool) (unlocated : Tag → Bool) (v : AbsVal) :
    Bool := Id.run do
  if v.tags.contains .tany then return true
  if v.tags.any fun t => unlocated t && !v.locs.any (·.cls.tag == t) then return true
  let mut seen : Fset Loc := v.locs.filter follows
  let mut frontier := seen
  -- Each round adds at least one location, and the heap has at most its size of them.
  for _ in [0:st.heap.size] do
    if frontier.isEmpty then break
    let mut next : Fset Loc := []
    for (key, value) in st.heap.toList do
      if key.1 ∈ frontier then
        if value.tags.contains .tany then return true
        if value.tags.any fun t => unlocated t && !value.locs.any (·.cls.tag == t) then return true
        for l in value.locs do
          if follows l && !(l ∈ seen) then
            next := l :: next
            seen := l :: seen
    frontier := next
  return false

/-- Whether instances of `className` hash by the generated `__hash__` of a frozen dataclass, which
hashes their fields. -/
def hashesFields (classes : ClassTable) (className : String) : Bool :=
  match hashKind classes className with
  | .fields _ => true
  | _ => false

/-- Whether instances of `className` compare by the `__eq__` that `@dataclass` generates, which
compares their fields. -/
def comparesFields (classes : ClassTable) (className : String) : Bool :=
  (classes.getCls? className).any fun info =>
    info.fullMro.any fun c => (classes.getCls? c).any (·.isDataclass)

/-- Whether hashing `v` may run the hash of a value of unknown type: `v` itself, or an element of
a tuple or a field of a frozen dataclass instance that `v` may be, at any depth. A list, a dict or
a set is unhashable and raises TypeError without hashing its elements. -/
def mayHashAny (classes : ClassTable) (st : AState) (v : AbsVal) : Bool :=
  let follows : Loc → Bool := fun l => match l.cls with
    | .tuple => true
    | .obj c => hashesFields classes c
    | _ => false
  reachesAny st follows (fun
    | .ttuple => true
    | .tobj c => hashesFields classes c
    | _ => false) v

/-- Whether comparing `v` may run a method of a value of unknown type: `v` itself, or a value
that `v` holds at any depth, as a builtin container or a dataclass instance, whose generated
`__eq__` compares the fields. CPython runs such a value's own methods when it compares it, e.g.
`x in [d]` calls `x.__eq__(d)`, which may run any code. -/
def mayHoldAny (classes : ClassTable) (st : AState) (v : AbsVal) : Bool :=
  let containerTags : List Tag :=
    [.tlist, .tdict, .tdictkeys, .tdictitems, .tdictvalues, .tset, .ttuple]
  reachesAny st (fun l => match l.cls with
      | .obj c => comparesFields classes c
      | _ => true)
    (fun
      | .tobj c => comparesFields classes c
      | t => containerTags.contains t) v

/-- Whether a lookup in `receiver`, a dict or a set, may compare the key with a stored key whose
comparison runs a method of a value of unknown type (`mayHoldAny`): CPython compares a key with
each stored key of equal hash, by the stored key's own `__eq__` too. -/
def storedKeysMayHoldAny (classes : ClassTable) (st : AState) (receiver : AbsVal) : Bool :=
  let keys := receiver.locs.foldl (fun acc l => match l.cls with
    | .dict => acc.join (st.heapGet l .dictKeys)
    | .set => acc.join (st.heapGet l .elem)
    | _ => acc) AbsVal.bot
  (receiver.tags.any fun t => (t == .tdict || t == .tset) &&
    !receiver.locs.any (·.cls.tag == t)) || mayHoldAny classes st keys

/-- Whether formatting a value may run the program's code: `mayRunUserCode` holds of it, or it
is a container that holds such a value (`containerHoldsUserCode`). -/
def mayReachUserCode (st : AState) (v : AbsVal) : Bool :=
  mayRunUserCode v || containerHoldsUserCode st v

/-- The obligation of a site where CPython may run the program's code that the analysis doesn't
follow there, e.g. the `__str__` that an f-string calls. -/
def obligeSkipped (p : Pos) (what : String) : M Unit :=
  oblige p "skipped-user-code"
    s!"{what} may run the program's code, which the analysis doesn't follow here"

def joinOutcome (old new : String) : String :=
  let parts := old.splitOn " | "
  if parts.contains new then old else old ++ " | " ++ new

/-- A row whose kind differs from the site's own kind was produced by a nested
    protocol step, not by this site's dispatch. -/
def resCase (p : Pos) (kind desc tag outcome : String) : M Unit :=
  modify fun c =>
    let lbl := ctxLabel c
    let key := ctxKey c
    -- The functions below read the policy, not `c`, so that `c` doesn't hold the residuals
    -- while they are updated.
    let policy := c.policy
    let fresh : Residual :=
      { line := p.line
        col := p.col
        kind := kind
        desc := desc
        ord := c.ordCtr }
    let updRows := fun (cases : List (String × String))
        (errors : Fset String) =>
      if outcome.startsWith "!" then
        let cls := (outcome.drop 1).toString
        -- The `code` tag marks a failure propagating out of called code. The
        -- policy governs machine raises only, so labelling such a row `abort`
        -- claims an assertion failure the analysis never made: an explicit
        -- `raise ValueError` reaching here has no abort obligation, and the
        -- exception is a modelled edge.
        let shown := if tag != "code" && policy.aborts (excCategory cls)
          then s!"abort {cls}" else cls
        (cases, Fset.insert s!"{tag} -> {shown}" errors)
      else match cases.find? (·.1 == tag) with
        | some _ =>
          (cases.map (fun (t, o) =>
            if t == tag then (t, joinOutcome o outcome) else (t, o)), errors)
        | none => (cases ++ [(tag, outcome)], errors)
    let upd := fun (r : Residual) =>
      if r.kind != kind then
        -- Keep failures visible in `errors`; the step itself is not a target.
        let es := if outcome.startsWith "!" then
            let cls := (outcome.drop 1).toString
            let shown := if tag != "code" && policy.aborts (excCategory cls)
              then s!"abort {cls}" else cls
            Fset.insert s!"{tag} -> {shown}" r.errors
          else r.errors
        -- The step's failure is the site's in this context too.
        let r := if outcome.startsWith "!" then
            let cls := (outcome.drop 1).toString
            let shown := if tag != "code" && policy.aborts (excCategory cls)
              then s!"abort {cls}" else cls
            r.updateSlice key lbl fun slice =>
              { slice with errors := Fset.insert s!"{tag} -> {shown}" slice.errors }
          else r
        { r with
          steps := r.steps ++ [(kind, tag, outcome)]
          errors := es }
      else
      let (cs, es) := updRows r.cases r.errors
      let r := r.updateSlice key lbl fun slice =>
        let (scs, ses) := updRows slice.cases slice.errors
        { slice with cases := scs, errors := ses }
      { r with
        cases := cs
        errors := es
        reached := true }
    let reportedErrors := if outcome.startsWith "!" then
        c.reportedErrors.insert (outcome.drop 1).toString
      else c.reportedErrors
    match c.residualMap[p.id]? with
    | some r =>
      -- The residual leaves the map before the update, so that the update owns it and its
      -- per-context slices, which a recursion can make many of, instead of copying them.
      { c with residualMap := (c.residualMap.erase p.id).insert p.id (upd r), reportedErrors }
    | none => { c with ordCtr := c.ordCtr + 1
                       residualMap := c.residualMap.insert p.id (upd fresh)
                       reportedErrors }

/-- `resCase p kind desc tag s!"!{cls}"` for each class of `classes` in turn, in one update: each
`resCase` inserts its row into the errors one at a time, which costs a search of them. Inserting
them in turn puts the new rows first, the last one first. -/
def resCaseRaises (p : Pos) (kind desc tag : String) (classes : List String) : M Unit := do
  if classes.isEmpty then return
  modify fun c =>
    let lbl := ctxLabel c
    let key := ctxKey c
    let fresh : Residual :=
      { line := p.line
        col := p.col
        kind := kind
        desc := desc
        ord := c.ordCtr }
    let rows := classes.map fun cls =>
      let shown := if tag != "code" && c.policy.aborts (excCategory cls)
        then s!"abort {cls}" else cls
      s!"{tag} -> {shown}"
    let addAll := fun (errors : Fset String) => Fset.union rows.reverse errors
    let upd := fun (r : Residual) =>
      let r' := r.updateSlice key lbl fun slice => { slice with errors := addAll slice.errors }
      if r.kind != kind then
        { r' with
          steps := r.steps ++ classes.map fun cls => (kind, tag, s!"!{cls}")
          errors := addAll r.errors }
      else
        { r' with errors := addAll r.errors, reached := true }
    let reportedErrors := classes.foldl (fun errors cls => errors.insert cls) c.reportedErrors
    match c.residualMap[p.id]? with
    | some r =>
      { c with residualMap := (c.residualMap.erase p.id).insert p.id (upd r), reportedErrors }
    | none => { c with ordCtr := c.ordCtr + 1
                       residualMap := c.residualMap.insert p.id (upd fresh)
                       reportedErrors }

/-- Claim a site's residual kind and description before anything it evaluates
    can record against the same node. Adds no outcome rows. -/
def resSite (p : Pos) (kind desc : String) : M Unit :=
  modify fun c =>
    match c.residualMap[p.id]? with
    | some _ => c
    | none =>
      { c with
        ordCtr := c.ordCtr + 1
        residualMap := c.residualMap.insert p.id
          { line := p.line, col := p.col, kind, desc, ord := c.ordCtr } }

/-- Record an outcome on a site that already has a residual, reusing its kind
    and description. A hook invoked while evaluating a site must not decide how
    that site is classified. -/
def resCaseAt (p : Pos) (fallbackKind fallbackDesc tag outcome : String) :
    M Unit := do
  let c ← get
  match c.residualMap[p.id]? with
  | some existing => resCase p existing.kind existing.desc tag outcome
  | none => resCase p fallbackKind fallbackDesc tag outcome

/-- Report an outcome only if the site already has a residual.

    A propagating exception is an outcome of an operation that dispatches, and
    such a site already has a row from its own `resCase`. A structural node --
    `not`, an f-string, a literal -- resolves no target and has no row, so
    attaching to it would mint a dispatch site that does not exist. `resCaseAt`
    creates one; this does not, which is the difference between reporting an
    outcome and inventing a site. -/
def resCaseIfPresent (p : Pos) (tag outcome : String) : M Unit := do
  let c <- get
  match c.residualMap[p.id]? with
  | some existing => resCase p existing.kind existing.desc tag outcome
  | none => pure ()

/-- `classes` are the exceptional outcomes a statement produced. Attribution to
    a particular operand site is the transfer's business; what must not happen
    is an outcome that no site reports at all, which is how an empty-list
    `list.pop` came to have `IndexError` in its flow and nothing in the log. -/
def verifyReported (p : Pos) (before : Std.HashSet String)
    (classes : Fset String) : M Unit := do
  if classes.isEmpty then return
  let machineRaisedClasses := (← get).machineRaisedClasses
  let reportedErrors := (← get).reportedErrors
  -- The classes that the residual table reports are `reportedErrors`. A class the interpreter
  -- never machine-raised cannot be an interpreter outcome, so it came from an explicit `raise`,
  -- which is not a dispatch site. `machineRaises` is not consulted for the reported classes:
  -- it is populated by the raise itself, so counting it would make the check vacuous.
  -- Provenance itself does not survive the legacy AMulti bridge, which carries
  -- only a class set, so this criterion stands in for it until statement
  -- routing stops going through AMulti.
  for cls in classes do
    if machineRaisedClasses.contains cls && !(reportedErrors.contains cls)
        && !(before.contains cls) then
      oblige p "unreported-outcome"
        s!"{cls} is an outcome of this statement but no site reports it"

def resExpr (p : Pos) (src : String) : M Unit :=
  modify fun c =>
    { c with residualMap := modifyResidual c.residualMap p.id fun r => { r with expr := src } }

def resAt (p : Pos) (st : AState) : M Unit :=
  modify fun c =>
    if !c.keepStates then c else
    { c with residualMap := modifyResidual c.residualMap p.id fun r =>
        let key := st.frames.digest
        let atSts := match r.atSts[key]? with
          | some (ord, prev) => r.atSts.insert key (ord, prev.join st)
          | none => r.atSts.insert key (r.atSts.size, st)
        { r with atSts } }

def resResult (p : Pos) (v : AbsVal) : M Unit :=
  modify fun c =>
    let key := ctxKey c
    let label := ctxLabel c
    { c with residualMap := modifyResidual c.residualMap p.id fun r =>
        let r := r.updateSlice key label fun slice =>
          { slice with result := slice.result.join v }
        -- The site's result is the join of each context's result.
        { r with result := r.result.join v } }

/-- Record that an evaluation of the site's expression finished in the current context, and
    whether it finished normally. Only a site that already has a residual records it. -/
def resFinished (p : Pos) (normal : Bool) : M Unit :=
  modify fun c =>
    let key := ctxKey c
    let label := ctxLabel c
    { c with residualMap := modifyResidual c.residualMap p.id fun r =>
        r.updateSlice key label fun slice =>
          { slice with evaluated := true, normal := slice.normal || normal } }

def resUpdate (p : Pos) (mode : String) : M Unit :=
  modify fun c =>
    { c with residualMap := modifyResidual c.residualMap p.id fun r =>
        { r with updates := Fset.insert mode r.updates } }

/-- Record the state at a program point.

    The `line == 0` guard skips the nodes CPython gives no position to -- the
    operator families and `expr_context`. `Label.lean` maps those categories to
    line 0 for exactly this test. -/
def snapAt (pp : PP) (p : Pos) (st : AState) : M Unit :=
  if p.line == 0 then pure () else
  modify fun c =>
    let key := addrAt c pp
    -- Without `keepStates`, the point only records that it has a state.
    let joined := if !c.keepStates then AState.empty else match c.states[key]? with
      | some (_, old) => old.join st
      | none => st
    { c with states := c.states.insert key (p, joined) }

/-- The state at a node. -/
def snap (p : Pos) (st : AState) : M Unit := snapAt (.node p.id) p st

/-- The state at a join a node induces: a loop head, an `if` merge, a handler
    entry. -/
def snapJoin (kind : JoinKind) (p : Pos) (st : AState) : M Unit :=
  snapAt (.join p.id kind) p st

/-- The per-line view, **derived** by folding `states` and joining by line.

    A computed projection rather than a second map, so the line view cannot drift
    from the per-point view. The rendered output reads this. -/
def lineStates (c : Actx) : Std.HashMap Nat AState :=
  -- Joined per call context first, so that the joins stay within one context's allocation
  -- sites (`NodeId.inFrames`); then without call sites, per line.
  let perContext : Std.HashMap (Nat × UInt64) AState :=
    c.states.fold (init := {}) fun acc _ (p, st) =>
      let key := (p.line, st.frames.digest)
      match acc[key]? with
      | some old => acc.insert key (old.join st)
      | none => acc.insert key st
  perContext.fold (init := {}) fun acc (line, _) st =>
    let st := st.withoutFrames
    match acc[line]? with
    | some old => acc.insert line (old.join st)
    | none => acc.insert line st

def markCalled (n : String) : M Unit :=
  modify fun c => { c with called := c.called.insert n }

-- ----------------------------------------------------------- exceptions


/-- Whether an enclosing handler in the analysed program catches this class, given the context's
`activeHandlers` and `classes`. -/
def handledHere (activeHandlers : List (Fset String)) (classes : ClassTable) (cls : String) : Bool :=
  activeHandlers.any fun caught =>
    caught.any fun handler =>
      handler == cls || (excMro classes cls).contains handler

/-- Machine raise under the abort policy. An abort-category class emits
    an obligation and contributes no exceptional continuation (the
    success path continues as if the raise were proven absent); a
    modeled class joins the exception flow as before. Explicit user
    raises never come through here, and neither does a class an enclosing
    handler catches: pruning that would kill a live handler. -/

def mraise (p : Pos) (e : Exc) (st : AState) (ts : Fset String)
    (declaredCategory : Option String := none) : M Exc := do
  let policy := (← get).policy
  let activeHandlers := (← get).activeHandlers
  let classes := (← get).classes
  -- The step goes through each class, e.g. each exception class of the program that an opaque
  -- call may raise, so it costs one more step per `classUnit` of them.
  if !(← spendSteps (ts.length / classUnit)) then return e
  -- The classes that don't abort, last first.
  let mut modelled : Fset String := []
  for cls in ts do
    -- `declaredCategory` marks a raise *our* semantics declares rather than one
    -- CPython performs. A violated parameter annotation is the case: CPython
    -- does not check annotations at runtime, so the call raises nothing there,
    -- and we stop because we cannot continue soundly -- not because an
    -- exception happens. Two consequences follow. Its category is not derived
    -- from the class, since the class is only how the failure would eventually
    -- surface. And it is uncatchable: `handledHere` suppresses an abort because
    -- pruning a class a handler catches would kill a live handler, but no
    -- `except TypeError` can catch an exception no execution produces.
    let cat := declaredCategory.getD (excCategory cls)
    let aborts := policy.aborts cat &&
      (declaredCategory.isSome || !handledHere activeHandlers classes cls)
    let mode := if aborts then RMode.abort else RMode.model
    -- One syntactic site is reached from several escape contexts: each user
    -- function is analyzed standalone as its own entry point, and again inlined
    -- at every call. A context whose enclosing `try` catches the class models
    -- it; one without a handler aborts. The log carries one row per (site,
    -- class), so the two verdicts must be combined rather than raced: `abort`
    -- wins, because it is a proof duty owed for the context that does not
    -- handle the raise, and dropping it would discharge that duty for free.
    modify fun c =>
      match c.machineRaiseIndex[(p.id, cls)]? with
      | some i =>
        if c.machineRaiseList[i]?.any (·.mode == RMode.abort) || mode == RMode.model then c
        else { c with machineRaiseList := c.machineRaiseList.modify i fun r => { r with mode } }
      | none =>
        -- The position is read before the push, so that the push owns the list and doesn't copy it.
        let position := c.machineRaiseList.size
        { c with
          machineRaiseList := c.machineRaiseList.push ⟨p.id, p.line, p.col, cls, mode⟩
          machineRaiseIndex := c.machineRaiseIndex.insert (p.id, cls) position
          machineRaisedClasses := c.machineRaisedClasses.insert cls }
    if aborts then
      oblige p s!"abort:{cls}"
        s!"machine raise of {cls} aborts under policy ({cat}=abort): prove this site safe"
    else
      modelled := cls :: modelled
  -- Each class becomes a case of its own with the state `st`, which later joins with the other
  -- cases of its class, so each pays for a pass over `st` (`spendPasses`).
  if !(← spendPasses st modelled.length) then return e
  -- One join of `st` and one union of the classes, for all of them.
  pure (Exc.add e st modelled)

-- ------------------------------------------------------------- helpers

/-- Hash `value` at a key or element position (`AState.hashability`). `flow` is the outcome when
the hash succeeds, and it stays only when `value` may be hashable. A value that may be
unhashable, e.g. a list, adds a TypeError raised from `st`. -/
def hashOrRaise (p : Pos) (value : AbsVal) (st : AState) (flow : Flow) : M Flow := do
  -- An empty value, e.g. the keys of `{}`, hashes nothing.
  if value.isBot then return flow
  -- A value of unknown type hashes by its own `__hash__`, which may run any code.
  if mayHashAny (← get).classes st value then
    oblige p "dispatch-any" "hashing a value that may be of unknown type"
  let (mayUnhash, mayHash) := st.hashability (← get).classes 4 value
  let mut result := if mayHash then flow else { raised := flow.raised }
  if mayUnhash then
    -- The normal case is recorded too, so that a hash that may fail doesn't read as certain.
    if mayHash then resCase p "hash" "key" "value" "hashed"
    resCase p "hash" "key" "value" "!TypeError"
    let modeled ← mraise p {} st ["TypeError"]
    let raisedState := modeled.st.getD st
    result := result.join { raised := { cases := modeled.tags.map fun cls =>
      { cls, value := AbsVal.bot, state := raisedState, origin := p } } }
  if st.mayNestDeeplyAsKey (← get).classes value then
    resCase p "hash" "key" "nested" "!RecursionError"
    let modeled ← mraise p {} st ["RecursionError"]
    let raisedState := modeled.st.getD st
    result := result.join { raised := { cases := modeled.tags.map fun cls =>
      { cls, value := AbsVal.bot, state := raisedState, origin := p } } }
  pure result

/-- The TypeError that hashing `value` may raise, as an `Exc`, for the transfers that collect
their raises that way; `{}` when `value` is surely hashable. -/
def hashRaise (p : Pos) (value : AbsVal) (st : AState) : M Exc := do
  if mayHashAny (← get).classes st value then
    oblige p "dispatch-any" "hashing a value that may be of unknown type"
  let (mayUnhash, mayHash) := st.hashability (← get).classes 4 value
  let mut out : Exc := {}
  if mayUnhash then
    if mayHash then resCase p "hash" "key" "value" "hashed"
    resCase p "hash" "key" "value" "!TypeError"
    out ← mraise p out st ["TypeError"]
  if st.mayNestDeeplyAsKey (← get).classes value then
    resCase p "hash" "key" "nested" "!RecursionError"
    out ← mraise p out st ["RecursionError"]
  pure out

def readName (st : AState) (x : String) : M AbsVal := do
  let v := st.envGet x
  if v.tags == [Tag.tunbound] then
    let c ← get
    match c.glb.find? (·.1 == x) with
    | some (_, g) => pure g
    | none =>
      if x == "NotImplemented" then pure (V [.tnotimpl])
      else if builtinTypeNames.contains x || builtinExcs.contains x then
        pure (V [.ttype] (classes := [x]))
      else if builtinFuncs.contains x then pure (V [.tfunc] (funcs := [x]))
      else pure v
  else pure v


def annAtomTags (t : ClassTable) (n : String) : Option (Fset Tag) :=
  match n with
  | "int" => some [Tag.tbool, Tag.tint]
  | "bool" => some [Tag.tbool]
  | "float" => some [Tag.tbool, Tag.tint, Tag.tfloat]
  | "complex" => some [Tag.tbool, Tag.tint, Tag.tfloat, Tag.tcomplex]
  | "str" => some [Tag.tstr]
  | "None" | "NoneType" => some [Tag.tnone]
  | "list" | "List" => some [Tag.tlist]
  | "dict" | "Dict" => some [Tag.tdict]
  | "set" | "Set" => some [Tag.tset]
  | "tuple" | "Tuple" => some [Tag.ttuple]
  | "NotImplemented" | "NotImplementedType" => some [Tag.tnotimpl]
  | _ =>
    match t.getCls? n with
    | some ci =>
      if ci.isTypedDict then some [Tag.tdict]
      else some ((subclassClosure t n).map Tag.tobj)
    | none => none

partial def annTags (t : ClassTable) : Ann → Option (Fset Tag)
  | .any => none
  | .atom n => annAtomTags t n
  | .union members => do
    let mut out : Fset Tag := []
    for a in members do
      let ts ← annTags t a
      out := Fset.union ts out
    pure out
  | .generic n _ _ => annAtomTags t n
  | .literal values =>
    some (values.foldl (fun out v =>
      Fset.insert (match v with
        | .cint _ => .tint | .cbool _ => .tbool | .cfloat _ => .tfloat
        | .cstr _ => .tstr | .cnone => .tnone) out) [])
  | .required a | .notRequired a | .readOnly a => annTags t a

structure AnnStrings where
  hasString : Bool := false
  literals  : Fset String := []
  isOpen    : Bool := false
deriving Inhabited

partial def annStrings : Ann → AnnStrings
  | .any => {}
  | .atom "str" => ⟨true, [], true⟩
  | .atom _ => {}
  | .generic _ _ _ => {}
  | .literal values =>
    let ss := values.filterMap (fun v => match v with
      | .cstr s => some s | _ => none)
    ⟨!ss.isEmpty, ss.foldr Fset.insert [], false⟩
  | .union members =>
    members.foldl (fun out a =>
      let d := annStrings a
      ⟨out.hasString || d.hasString,
       Fset.union out.literals d.literals,
       out.isOpen || d.isOpen⟩) {}
  | .required a | .notRequired a | .readOnly a => annStrings a

/-- Assume-side of a contract: meet with the annotation's tag set; an
    unknown (`any`) value is not refined (no witness region). -/
def assumeAnn (t : ClassTable) (v : AbsVal) (a : Ann) : AbsVal :=
  match annTags t a with
  | none => v
  | some tags =>
    if Tag.tany ∈ v.tags then v
    else
      let narrowed :=
        v.restrictTags (Fset.insert Tag.tunbound (Fset.insert Tag.tuninit tags))
      let sd := annStrings a
      if Tag.tstr ∈ narrowed.tags && sd.hasString && !sd.isOpen then
        -- A closed `Literal[...]` names the strings exactly, so the `str` side
        -- of the bag becomes those and stops being open. Literals of other tags
        -- are left alone: the annotation says nothing about them, and with one
        -- bag per value that has to be said explicitly.
        let refined := if narrowed.strOpen then sd.literals
          else Fset.inter narrowed.strLits sd.literals
        { narrowed with
          lits := Fset.union
            (narrowed.lits.filter (fun l => decide (l.tag ≠ Tag.tstr)))
            (refined.map Lit.lstr)
          litsOpen := narrowed.litsOpen.filter (fun t => decide (t ≠ Tag.tstr)) }
      else narrowed

def annEntailed (t : ClassTable) (v : AbsVal) (a : Ann) : Bool :=
  match annTags t a with
  | none => true
  | some tags =>
    let tagsOk := Fset.subset (v.tags.filter (fun tg =>
      tg != Tag.tany && tg != Tag.tunbound && tg != Tag.tuninit &&
      tg != Tag.tmissing)) tags
    let sd := annStrings a
    let stringsOk := if Tag.tstr ∈ v.tags && sd.hasString && !sd.isOpen
      then !v.strOpen && Fset.subset v.strLits sd.literals
      else true
    tagsOk && stringsOk && !(Tag.tany ∈ v.tags)

/-- Heap-aware contract entailment. Bottom collection edges represent an
    empty collection and satisfy every element contract vacuously; a top-level
    unknown value never entails a concrete annotation. -/
partial def annEntailedDeep (fuel : Nat) (t : ClassTable) (st : AState)
    (v : AbsVal) (a : Ann) : Bool :=
  if v.isBot then true
  else if fuel == 0 || !annEntailed t v a then false
  else
    let recur := annEntailedDeep (fuel - 1) t st
    match a with
    | .any => true
    | .required inner | .notRequired inner | .readOnly inner =>
      recur v inner
    | .union members =>
      -- A value entails a union when every *part* of it is covered by some
      -- member, not when the whole of it entails one member. `int | None`
      -- materializes to `{int, none}`, which entails neither `int` nor `None`
      -- alone, so requiring one member rejected every union annotation --
      -- including the one the value had just been built from by
      -- `materializeAnn`. Silent while this was a soft note; an abort once the
      -- call site started enforcing it.
      members.any (fun member => recur v member) ||
      (let slices := members.map (fun member => (member, assumeAnn t v member))
       let covered := slices.foldl (fun acc slice => acc.join slice.2) AbsVal.bot
       -- Every tag of the value belongs to some member, and each member's
       -- slice satisfies that member in full.
       --
       -- Precision debt, in the sound direction: the slice is cut by tags, so
       -- `list[int] | list[str]` against two list locations puts both in each
       -- slice and neither member accepts both. That rejects, which costs an
       -- obligation rather than dropping one.
       v.tags.all (fun tg => covered.tags.contains tg) &&
       slices.all (fun slice => recur slice.2 slice.1))
    | .literal _ => annEntailed t v a
    | .generic name args variadic =>
      let matching := fun (cls : LocCls) =>
        v.locs.filter (fun location => location.cls == cls)
      match name with
      | "list" | "List" =>
        let locations := matching .list
        !locations.isEmpty && locations.all (fun location =>
          recur (st.heapGet location .elem) (args.headD .any))
      | "set" | "Set" =>
        let locations := matching .set
        !locations.isEmpty && locations.all (fun location =>
          recur (st.heapGet location .elem) (args.headD .any))
      | "dict" | "Dict" =>
        let locations := matching .dict
        !locations.isEmpty && locations.all (fun location =>
          recur (st.heapGet location .dictKeys) (args.headD .any) &&
          recur (st.heapGet location .dictValues) (args[1]?.getD .any))
      | "tuple" | "Tuple" =>
        let locations := matching .tuple
        if variadic then
          !locations.isEmpty && locations.all (fun location =>
            recur (st.heapGet location .elem) (args.headD .any))
        else
          -- The slot counts of all the tuples, in one pass over the heap.
          let counts := st.tupleSlotCounts locations
          !locations.isEmpty && locations.all (fun location =>
            counts.getD location 0 == args.length &&
              args.zipIdx.all (fun (slotAnn, index) =>
                let slot := st.heapGet location (.tupleSlot index)
                !slot.isBot && recur slot slotAnn))
      | _ => annEntailed t v a
    | .atom name =>
      match t.getCls? name with
      | some info =>
        if info.isTypedDict then
          -- A TypedDict is structural: `{"name": "w"}` *is* an `InventoryRow`
          -- at runtime, and there is no nominal tag to check. Requiring a
          -- `LocCls.td` location rejected every locally built row, because a
          -- dict literal allocates a plain `dict` -- only a parameter
          -- materialized from the annotation gets the `td` class. So both
          -- carry the shape, and the shape is what is checked.
          let locations := v.locs.filter (fun location =>
            location.cls == LocCls.td name || location.cls == LocCls.dict)
          !locations.isEmpty && locations.length == v.locs.length &&
            locations.all (fun location =>
              -- A required key must have a *cell*. Reading its value and
              -- testing for `tmissing` cannot see a key that was never
              -- written at all, which is exactly how a dict literal omits one.
              info.fields.all (fun field =>
                let value := st.heapGet location (.literalKey field.name)
                let present := value.withoutTags [.tmissing]
                (!field.required ||
                    (st.heapHas location (.literalKey field.name) &&
                      !(Tag.tmissing ∈ value.tags))) &&
                  match field.ann with
                  | some fieldAnn => recur present fieldAnn
                  | none => true)
              -- An undeclared key means the value is not of this shape. The
              -- key summary answers it: closed, and every literal declared.
              && (let keys := st.heapGet location .dictKeys
                  !keys.strOpen &&
                    keys.strLits.all (fun key =>
                      info.fields.any (·.name == key))))
        else annEntailed t v a
      | none => annEntailed t v a


def genExcOf (v : AbsVal) : M (Fset String) := do
  let c ← get
  let mut out : Fset String := []
  for l in v.locs do
    if l.cls == LocCls.gen then
      -- `genExc` is keyed by the generator's node; a generator made in a call has that node's
      -- path under a site of its own (`NodeId.inFrames`).
      match c.genExc.find? (·.1.path == l.site.path) with
      | some (_, ts) => out := Fset.union ts out
      | none => pure ()
  return out

/-- Adds the exceptions that the body of a generator in `iterator` may raise when it is resumed.
`genExc` holds them as `excsAfterGenM` gives them. -/
def addGeneratorRaises (position : Pos) (flow : Flow) (iterator : AbsVal) (state : AState) :
    M Flow := do
  let mut output := flow
  for cls in ← genExcOf iterator do
    output := output.addRaised {
      cls
      value := AbsVal.bot
      state
      origin := position
    }
  pure output


def alwaysTruthyObj (t : ClassTable) (c : String) : Bool :=
  (resolveMethod t c "__bool__").isNone && (resolveMethod t c "__len__").isNone


/-- The havoc half of the assert/havoc/assume contract for opaque calls:
    every heap cell reachable from the escaping arguments is joined with
    its contract-met value (the field's declared annotation when one
    exists, `any` otherwise). This revises stale narrowing: a cell
    refined to `int` out of a declared `int | str | None` returns to the
    declaration after code the analyzer cannot see may have mutated it.
    Locals are untouched, because Python binds values, not cells. -/
def havocReachable (p : Pos) (args : List AbsVal) (st : AState) :
    M AState := do
  let classes := (← get).classes
  let roots := args.foldl (fun acc v => Fset.union v.locs acc) []
  let locs := reachableLocs st roots
  if locs.isEmpty then return st
  oblige p "external-havoc"
    "opaque call: reachable cells widened to their declared contracts; external code is assumed to respect field annotations"
  let mut st := st
  for ((l, f), _) in st.heap do
    if locs.contains l then
      let contract : AbsVal :=
        match l.cls with
        | .obj cn =>
          match classes.find? (·.1 == cn), f with
          | some (_, ci), .field name =>
            match ci.fields.find? (·.name == name) with
            | some field =>
              match field.ann with
              | some ann =>
                match annTags classes ann with
                | some tags => V tags
                | none => anyV
              | none => anyV
            | none => anyV
          | _, _ => anyV
        | _ => anyV
      -- External code may also remove a literal key.
      let contract := match f with
        | .literalKey _ => contract.join (V [.tmissing])
        | _ => contract
      st := st.heapJoin l f contract
  -- External code may add to or empty any collection it can reach.
  for l in locs do
    if l.cls.tracksEmptiness then st := st.emptinessSet l .top
  return st

-- ------------------------------------------------------ the interpreter


-- ---------------------------------------------- memoized dispatch lookups

/-- Memoized method resolution: the C3 walk for (class, accessor) runs
    once per key; every later dispatch of the same pair, dunders
    included, is a cache hit. -/
def resolveMethodM (cn m : String) : M (Option (String × FuncDef)) := do
  let c ← get
  match c.resolveCache.get? (cn, m) with
  | some r => pure r
  | none =>
    let r := resolveMethod c.classes cn m
    modify fun c => { c with resolveCache := c.resolveCache.insert (cn, m) r }
    pure r

/-- `super()` resolution: the first definer of `m` after `owner` on the
    *receiver's* MRO. Shares the resolve cache by keying on the owner too, so
    the same `(runtime, owner, m)` triple walks the chain once. -/
def resolveMethodAfterM (runtime owner m : String) :
    M (Option (String × FuncDef)) := do
  let c ← get
  let key := (runtime, s!"@after:{owner}:{m}")
  match c.resolveCache.get? key with
  | some r => pure r
  | none =>
    let r := resolveMethodAfter c.classes runtime owner m
    modify fun c => { c with resolveCache := c.resolveCache.insert key r }
    pure r

/-- Write one key of a TypedDict, whichever operation is doing the writing.

    This existed three times -- `RuleDict`, `RuleObjects`, `RuleAnalyzer` --
    and the copies had already diverged once: two dropped the heap write for an
    undeclared key, so `row["bogus"] = 1` failed a later entailment check while
    `row.update(bogus=1)` passed it in the same program. All three raised
    `shape-break`, so the store was flagged either way; what diverged was the
    heap, which is the part no obligation reports.

    They differed in exactly two things, and both are now table data: which
    `ShapeOp` is writing, and the verb the declared-type obligation uses. So the
    function is one definition taking the operation.

    `definite` is a separate condition, not a separate rule: a conditional write
    cannot be strong even when the target is unambiguous. -/
def updateTypedDictField (operation : ShapeOp) (p : Pos) (receiver : AbsVal)
    (location : Loc) (typeName key : String) (info : ClassInfo)
    (value : AbsVal) (definite : Bool) (state : AState) : M AState := do
  let classes := (← get).classes
  match info.fields.find? (·.name == key) with
  | some field =>
    if let some detail := shapeObligation operation typeName field then
      oblige p "shape-break" detail
    if let some annotation := field.ann then
      if !annEntailedDeep 16 classes state value annotation then
        oblige p "type-error" (declaredTypeObligation operation typeName key)
    let stored := match field.ann with
      | some annotation => assumeAnn classes value annotation
      | none => value
    let state :=
      if definite then state.heapStore receiver location (.literalKey key) stored
      else state.heapJoin location (.literalKey key) stored
    pure (state.heapJoin location .dictValues stored)
  | none =>
    if let some detail := undeclaredKeyObligation operation typeName key then
      oblige p "shape-break" detail
    -- The key really is added at runtime, so it is recorded even though the store
    -- breaks the declared shape: the heap has to describe the object that exists,
    -- not the one that was declared.
    pure <| (state.heapJoin location .dictKeys (strLitV key)).heapJoin
      location .dictValues value

/-- The first of these dunders that the class defines, with the name that hit.

    This is a *static* protocol chain: it advances because the method is absent
    from the MRO, decided before anything runs. `Plan.protocolChain` is the other
    kind -- it advances because a candidate *returned* `NotImplemented` -- and the
    two are not interchangeable, which is why this exists rather than reusing it.
    Python has both: `x in c` picks a method by what `type(c)` defines, while
    `a + b` runs `__add__` and only then decides whether to try `__radd__`.

    Taking the order as a list makes it data. `truth` and `membership` pass their
    chains in, so the sequence is visible at the call site instead of being implied
    by the indentation of nested `match ← resolveMethodM`. -/
def firstDefinedDunder (className : String) (names : List String) :
    M (Option (String × String × FuncDef)) := do
  for name in names do
    if let some (owner, function) ← resolveMethodM className name then
      return some (name, owner, function)
  return none

/-- Memoized exception MRO (handler matching). -/
def excMroM (e : String) : M (List String) := do
  let c ← get
  match c.excMroCache.get? e with
  | some r => pure r
  | none =>
    let r := excMro c.classes e
    modify fun c => { c with excMroCache := c.excMroCache.insert e r }
    pure r

def excCaughtM (raised handler : String) : M Bool := do
  pure ((← excMroM raised).contains handler)

/-- The exceptions that escape a generator's body, as its consumer sees them: a `StopIteration`,
or an instance of a subclass of it, becomes a `RuntimeError` (PEP 479). -/
def excsAfterGenM (ts : Fset String) : M (Fset String) :=
  ts.foldlM (init := []) fun out e => do
    pure (Fset.insert (if ← excCaughtM e "StopIteration" then "RuntimeError" else e) out)

/-- Memoized isinstance closure. -/
def subclassClosureM (cn : String) : M (List String) := do
  let c ← get
  match c.closureCache.get? cn with
  | some r => pure r
  | none =>
    let r := subclassClosure c.classes cn
    modify fun c => { c with closureCache := c.closureCache.insert cn r }
    pure r

/-- Runtime `isinstance` tags. This intentionally differs from annotation
    compatibility: Python's runtime hierarchy has `bool <: int`, but int,
    float, and complex are otherwise distinct concrete classes. -/
def builtinInstanceTags : String → Option (Fset Tag)
  | "object" => some [
      .tnone, .tbool, .tint, .tfloat, .tcomplex, .tstr,
      .tbytes, .tlist, .tdict, .tdictkeys, .tdictitems, .tdictvalues,
      .tset, .ttuple, .trange, .tgen, .ttype, .tunion, .tfunc,
      .tnotimpl]
  | "int" => some [.tbool, .tint]
  | "bool" => some [.tbool]
  | "float" => some [.tfloat]
  | "complex" => some [.tcomplex]
  | "str" => some [.tstr]
  | "bytes" => some [.tbytes]
  | "list" => some [.tlist]
  | "dict" => some [.tdict]
  | "set" => some [.tset]
  | "tuple" => some [.ttuple]
  | "range" => some [.trange]
  | _ => none

/-- The tags of the values that `isinstance(x, classExpr)` accepts, or `[]` when they aren't
    known, which narrows nothing. A program class accepts its subclasses; `object` accepts every
    value, program objects included; a builtin exception class accepts the builtin and the program
    classes that derive from it. A tuple accepts the union, unless one of its classes isn't known. -/
partial def isinstanceTagsM (classExpr : Expr) : M (Fset Tag) := do
  let classes := (← get).classes
  let localScopes := (← get).localScopes
  let programClasses := classes.map (·.1)
  match classExpr with
  | .name _ cn =>
    -- A local of the function, or of a function that encloses it, may bind any value to the
    -- name of a class of the module, e.g. `K = J`, so a local name gives no narrowing.
    if localScopes.any (·.contains cn) then return []
    match classes.getCls? cn with
    | some _ => pure ((← subclassClosureM cn).map Tag.tobj)
    | none =>
      if cn == "object" then
        pure (Fset.union ((builtinInstanceTags "object").getD [])
          ((programClasses ++ builtinExcs).map Tag.tobj))
      else
      match builtinInstanceTags cn with
      | some tags => pure tags
      | none =>
        if builtinExcs.contains cn then
          pure (((builtinExcs ++ programClasses).filter (fun raised =>
            (excMro classes raised).contains cn)).map Tag.tobj)
        else pure []
  | .tuplelit _ elements =>
    let mut out : Fset Tag := []
    for element in elements do
      let tags ← isinstanceTagsM element
      -- A class whose instances aren't known makes the whole tuple unknown.
      if tags.isEmpty then return []
      out := Fset.union tags out
    pure out
  | _ => pure []

/-- Whether `isinstance(x, classExpr)` holds for every value: `classExpr` is `object`, or a tuple
with `object` among its classes. -/
def isinstanceAcceptsAll (classExpr : Expr) : M Bool := do
  let c ← get
  let isObject : Expr → Bool
    | .name _ "object" => (c.classes.getCls? "object").isNone
    | _ => false
  match classExpr with
  | .tuplelit _ elements => pure (elements.any isObject)
  | e => pure (isObject e)

def unreached (c : Actx) : List String :=
  let fnames := c.funcs.map (·.1)
  let mnames := c.classes.flatMap (fun (cn, ci) =>
    ci.ownMethods.map (fun (m, _) => s!"{cn}.{m}"))
  (fnames ++ mnames).filter (fun n => !c.called.contains n)

end StrataPython.Admission.PyLateV0
