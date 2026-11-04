/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

/-
The analysis's bookkeeping: obligations, the per-site results, and the aliasing it assumes.
-/
module

public import StrataPython.Admission.PyLateV0.Machine

@[expose] public section

namespace StrataPython.Admission.PyLateV0.Tests.Bookkeeping

open StrataPython.Admission.PyLateV0

def ensure (condition : Bool) (message : String) : IO Unit :=
  if condition then pure () else throw (IO.userError message)

def position : Pos := ⟨9952, 3, 0⟩

/-- Two obligations of one kind at one node, with different details, are both kept: two
fields that `__init__` leaves unset are two facts. The same obligation twice is kept once. -/
def testObligationsByDetail : IO Unit := do
  let (_, context) := (do
      oblige position "init-missing" "A.x not set by __init__"
      oblige position "init-missing" "A.y not set by __init__"
      oblige position "init-missing" "A.x not set by __init__" : M Unit).run
    { policy := Policy.audit }
  let details := context.obligations.map fun o => (o.kind, o.detail)
  ensure (details == [("init-missing", "A.x not set by __init__"),
      ("init-missing", "A.y not set by __init__")])
    s!"unexpected obligations: {details}"

/-- A site that runs in two call contexts has the join of both results, and each context
keeps its own. Two calls on one line are two contexts with one label. -/
def testResultJoinsContexts : IO Unit := do
  let first : NodeId := NodeId.root.child 1
  let second : NodeId := NodeId.root.child 2
  let (_, context) := (do
      resCase position "call" ".copy(..)" "list" "builtin list.copy"
      modify fun c => { c with ctxStack := ["h:1"], ctxFrames := [(first, 1)] }
      resResult position (V [.tlist])
      modify fun c => { c with ctxStack := ["h:1"], ctxFrames := [(second, 2)] }
      resResult position (V [.tdict]) : M Unit).run
    { policy := Policy.audit }
  let some (_, residual) := context.residuals.find? (·.1 == position.id)
    | throw (IO.userError "no residual at the site")
  ensure (residual.result.tags == ((V [.tlist]).join (V [.tdict])).tags)
    s!"the site's result is not the join of its contexts: {repr residual.result.tags}"
  let slices := residual.slices.map fun slice => (slice.label, slice.result.tags)
  -- The case row was recorded at module level, which has no result.
  ensure (slices == [("module", []), ("h:1", [Tag.tlist]), ("h:1", [Tag.tdict])])
    s!"unexpected per-context results: {repr slices}"

/-- A site whose evaluation finished in a context records whether it finished normally there:
a call that fails on its argument after its dispatch row has a row but no normal completion. -/
def testFinished : IO Unit := do
  let (_, context) := (do
      resCase position "call" ".find(..)" "str" "builtin str.find"
      resCase position "call" ".find(..)" "str" "!TypeError"
      resFinished position false : M Unit).run
    { policy := Policy.audit }
  let some (_, residual) := context.residuals.find? (·.1 == position.id)
    | throw (IO.userError "no residual at the site")
  let slices := residual.slices.map fun s => (s.cases.length, s.evaluated, s.normal)
  ensure (slices == [(1, true, false)]) s!"unexpected completion: {repr slices}"

/-- Which parameters, and objects inside them, may be the same object. -/
def testAliasPairs : IO Unit := do
  let d : Loc := ⟨1, .dict, true⟩
  let s : Loc := ⟨2, .set, true⟩
  ensure (aliasPairs AState.empty [("d", V [.tdict] [d]), ("s", V [.tset] [s])] == (#[], false))
    "a dict and a set can't be the same object"
  let a : Loc := ⟨3, .obj "A", true⟩
  let b : Loc := ⟨4, .obj "B", true⟩
  ensure (aliasPairs AState.empty [("a", V [.tobj "A"] [a]), ("b", V [.tobj "B"] [b])] == (#[("a", "b")], false))
    "two user classes may share a subclass"
  let x : Loc := ⟨5, .obj "Box", true⟩
  let xa : Loc := ⟨6, .dict, true⟩
  let xb : Loc := ⟨7, .dict, true⟩
  let box := ((AState.empty.heapSet x (.field "a") (V [.tdict] [xa])).heapSet x (.field "b")
    (V [.tdict] [xb]))
  let pairs := aliasPairs box [("x", V [.tobj "Box"] [x])]
  ensure (pairs == (#[("x", "x.a"), ("x", "x.b"), ("x.a", "x.b")], false))
    s!"unexpected pairs inside one parameter: {pairs}"
  -- A tuple has an `elem` summary of its slots, as a materialized `tuple[dict, dict]` has.
  let p : Loc := ⟨8, .tuple, true⟩
  let st := (((AState.empty.heapSet p (.tupleSlot 0) (V [.tdict] [xa])).heapSet p (.tupleSlot 1)
    (V [.tdict] [xb])).heapSet p .elem (V [.tdict] [xa, xb]))
  let pairs := aliasPairs st [("p", V [.ttuple] [p])]
  ensure (pairs == (#[("p.t:0", "p.t:1")], false)) s!"unexpected pairs inside a tuple: {pairs}"
  -- Only the first two pairs are kept, and the third is reported as more.
  ensure ((aliasPairs box [("x", V [.tobj "Box"] [x])] 2) == (#[("x", "x.a"), ("x", "x.b")], true))
    "a pair beyond the kept ones isn't reported"

/-- Which classes a root's parameters are assumed to have exactly. -/
def testExactClasses : IO Unit := do
  ensure (exactClassesReached AState.empty [V [.tbool], V [.tnone]] == []) "bool and None can't be subclassed"
  let x : Loc := ⟨9, .obj "Box", true⟩
  let st := AState.empty.heapSet x (.field "n") (V [.tint])
  let classes := exactClassesReached st [V [.tobj "Box"] [x], V [.tstr]]
  ensure (classes == ["Box", "int", "str"]) s!"unexpected classes: {classes}"

/-- The budget: a step on a state costs one, one more per 64 cells and names (`stepCost`), and
one more per 64 frames of the call stack (`frameUnit`). It is spent while it can pay, and a step
it can't pay for marks the run. -/
def testSpendOn : IO Unit := do
  let big := (List.range 130).foldl (fun (st : AState) i =>
    st.heapSet ⟨NodeId.root.child i, .list, true⟩ .elem (V [.tint])) AState.empty
  ensure (stepCost AState.empty == 1 && stepCost big == 3)
    s!"unexpected costs: {stepCost AState.empty}, {stepCost big}"
  let (results, context) := (do
      let a ← spendOn AState.empty
      let b ← spendOn big
      let c ← spendOn big
      pure [a, b, c] : M (List Bool)).run { policy := Policy.audit, budget := 5 }
  ensure (results == [true, true, false]) s!"unexpected spends: {results}"
  ensure (context.budgetSpent && context.steps == 4 && context.budget == 0)
    s!"unexpected budget state: spent {context.budgetSpent}, steps {context.steps}"
  -- A step 130 calls deep costs two more.
  let (paid, deep) := (spendOn AState.empty).run
    { policy := Policy.audit, budget := 10, callStack := List.replicate 130 "f" }
  ensure (paid && deep.steps == 3 && deep.budget == 7)
    s!"unexpected deep step: paid {paid}, steps {deep.steps}"

/-- The passes of a step over several objects: each one beyond the first costs one more per 64
cells and names (`spendPasses`). One object costs nothing more, and passes that the budget can't
pay for mark the run and give `false`, so that the caller skips them. -/
def testSpendPasses : IO Unit := do
  let big := (List.range 130).foldl (fun (st : AState) i =>
    st.heapSet ⟨NodeId.root.child i, .list, true⟩ .elem (V [.tint])) AState.empty
  let (results, context) := (do
      let a ← spendPasses big 1
      let b ← spendPasses big 3
      let c ← spendPasses big 2
      pure [a, b, c] : M (List Bool)).run { policy := Policy.audit, budget := 5 }
  ensure (results == [true, true, false]) s!"unexpected passes: {results}"
  ensure (context.budgetSpent && context.steps == 4 && context.budget == 0)
    s!"unexpected budget state: spent {context.budgetSpent}, steps {context.steps}"

/-- The one-pass scans give what the scan of each location gives. `exactDictCellsOf` gives each
dict's literal-key cells as `exactDictCells` does: the same cells in the same order, without a key
that is only missing, and nothing for a location that isn't asked for. `tupleSlotCounts` gives each
tuple's slots as `tupleSlotCount` does. The keys and the values of a value that may be any of three
dicts are what the per-dict reads (`dictKeysAt`, `dictValuesAt`) give, joined in source order. -/
def testOnePassScans : IO Unit := do
  let dicts : List Loc := (List.range 3).map fun i => ⟨NodeId.root.child (10 + i), .dict, true⟩
  let st := dicts.zipIdx.foldl (fun (st : AState) (d, i) =>
    let st := (st.heapSet d .dictKeys (strLitV s!"k{i}")).heapSet d .dictValues (V [.tint])
    let st := (st.heapSet d (.literalKey s!"k{i}") (V [.tint])).heapSet d (.literalKey "both") (V [.tstr])
    st.heapSet d (.literalKey "gone") (V [.tmissing])) AState.empty
  let tuples : List Loc := (List.range 2).map fun i => ⟨NodeId.root.child (20 + i), .tuple, true⟩
  let st := tuples.zipIdx.foldl (fun (st : AState) (t, i) =>
    (List.range (i + 2)).foldl (fun st k => st.heapSet t (.tupleSlot k) (V [.tint])) st) st
  let cells := exactDictCellsOf st (dicts.take 2)
  for d in dicts.take 2 do
    ensure (reprStr (cells.getD d []) == reprStr (exactDictCells st d))
      s!"one pass gives other cells for {d.render}: {reprStr (cells.getD d [])}"
  ensure (!cells.contains (dicts.getD 2 default)) "one pass gives cells for a dict not asked for"
  let counts := st.tupleSlotCounts tuples
  for t in tuples do
    ensure (counts.getD t 0 == st.tupleSlotCount t) s!"one pass counts other slots for {t.render}"
  let sources := V [.tdict] dicts
  let keys := (dicts.foldl (fun out d => out.join (dictKeysAt st d)) AbsVal.bot).reduce
  let values := (dicts.foldl (fun out d => out.join (dictValuesAt st d)) AbsVal.bot).reduce
  ensure (reprStr (dictKeysOfSources st sources) == reprStr keys)
    s!"one pass reads other keys: {reprStr (dictKeysOfSources st sources)}"
  ensure (reprStr (dictValuesOfSources st sources) == reprStr values)
    s!"one pass reads other values: {reprStr (dictValuesOfSources st sources)}"

/-- The readers that read several dicts or tuples in one pass give what reading each one on its own
gives: the elements of two keys views and two items views (`elemOf`), the cases of the items views
(`dictViewItemCases`), and the check of a `tuple[int, int]` annotation on a value that may be any of
several tuples (`annEntailedDeep`), which holds exactly when it holds for each of them. -/
def testOnePassCallers : IO Unit := do
  let dicts : List Loc := (List.range 3).map fun i => ⟨NodeId.root.child (30 + i), .dict, true⟩
  let dict (i : Nat) : Loc := dicts.getD i default
  let st := dicts.zipIdx.foldl (fun (st : AState) (d, i) =>
    let st := (st.heapSet d .dictKeys (strLitV s!"k{i}")).heapSet d .dictValues (V [.tint])
    (st.heapSet d (.literalKey s!"k{i}") (V [.tint])).heapSet d (.literalKey "both") (V [.tstr]))
    AState.empty
  -- A view at a location of its own, over the dicts `ds`.
  let make (cls : LocCls) (k : Nat) (ds : List Loc) (st : AState) : Loc × AState :=
    let l : Loc := ⟨NodeId.root.child (40 + k), cls, true⟩
    (l, (st.heapSet l .dictViewSource (V [.tdict] ds)).heapSet l .elem (V [.tstr]))
  let (k1, st) := make .dictkeys 0 [dict 0, dict 1] st
  let (k2, st) := make .dictkeys 1 [dict 1, dict 2] st
  let (i1, st) := make .dictitems 2 [dict 0] st
  let (i2, st) := make .dictitems 3 [dict 2] st
  -- What each one reads on its own, one dict at a time.
  let keysOf (ds : List Loc) := (ds.foldl (fun out d => out.join (dictKeysAt st d)) AbsVal.bot).reduce
  let same (what : String) (got want : AbsVal) :=
    ensure (reprStr got == reprStr want) s!"{what}: {reprStr got}, but each on its own gives {reprStr want}"
  same "keys views" (elemOf st (V [.tdictkeys] [k1, k2]))
    ((keysOf [dict 0, dict 1]).join (keysOf [dict 1, dict 2])).reduce
  same "items views" (elemOf st (V [.tdictitems] [i1, i2])) ((V [.tstr]).join (V [.tstr])).reduce
  let cases (d : Loc) : List DictItemCase :=
    (exactDictCells st d).map fun (key, value) => { key := strLitV key, value }
  ensure (reprStr (dictViewItemCases st (V [.tdictitems] [i1, i2])) ==
      reprStr (cases (dict 0) ++ cases (dict 2))) "items cases differ from each dict's own"
  -- Tuples of 2, 3 and 2 int slots.
  let tuples : List Loc := (List.range 3).map fun i => ⟨NodeId.root.child (50 + i), .tuple, true⟩
  let st := tuples.zipIdx.foldl (fun (st : AState) (t, i) =>
    (List.range (if i == 1 then 3 else 2)).foldl (fun st k => st.heapSet t (.tupleSlot k) (V [.tint]))
      st) st
  let pair : Ann := .generic "tuple" [.atom "int", .atom "int"]
  let check (ls : List Loc) := annEntailedDeep 16 [] st (V [.ttuple] ls) pair
  for ls in [[tuples.getD 0 default, tuples.getD 2 default], tuples] do
    ensure (check ls == ls.all (fun t => check [t]))
      s!"the annotation check of {ls.length} tuples differs from each tuple's own"
  ensure (check [tuples.getD 0 default, tuples.getD 2 default] && !check tuples)
    "a tuple of 3 slots satisfies tuple[int, int], or tuples of 2 don't"

/-- A pair of `d.items()` holds what the dict held since `items()` made the pair's view, as in
CPython, where an iteration of the view makes each pair from what the dict holds then, and the pair
keeps it (`AState.joinIntoItemPairs`). After `d = {"a": 1}; ps = d.items(); d["a"] = "s"`, a pair
may hold the str, which an iteration after the write gives. After `d.clear(); d["b"] = "s"`, it
still holds the int, which a pair copied out before the clear keeps, and the key "b". A write that
adds nothing to the dict's cell reaches the pair too. A write into another dict, or into a dict that
doesn't name the pair (`.itemPairs`), changes no pair. -/
def testItemPairs : IO Unit := do
  let d : Loc := ⟨NodeId.root.child 60, .dict, true⟩
  let other : Loc := ⟨NodeId.root.child 61, .dict, true⟩
  let pair : Loc := ⟨NodeId.root.child 62, .tuple, true⟩
  let made := (((AState.empty.storeLiteralKey d "a" (V [.tint]) true).heapSet pair (.tupleSlot 0)
      (strLitV "a")).heapSet pair (.tupleSlot 1) (V [.tint])).heapSet pair .elem
      ((strLitV "a").join (V [.tint]))
  -- As `d.items()` makes it: the pair names the dict, and the dict names the pair.
  let made := (made.heapSet pair .dictViewSource (V [.tdict] [d])).heapSet d .itemPairs
    (V [.ttuple] [pair])
  let slot (st : AState) (i : Nat) := (st.heapGet pair (.tupleSlot i)).tags
  let written := made.storeLiteralKey d "a" (V [.tstr]) true
  ensure (Tag.tint ∈ slot written 1 && Tag.tstr ∈ slot written 1)
    s!"after d[\"a\"] = \"s\", the pair's value is {reprStr (slot written 1)}"
  let refilled := (made.storeLiteralKey d "a" (V [.tmissing]) true).storeLiteralKey d "b" (V [.tstr]) true
  ensure (Tag.tint ∈ slot refilled 1 && Tag.tstr ∈ slot refilled 1)
    s!"after d.clear(); d[\"b\"] = \"s\", the pair's value is {reprStr (slot refilled 1)}"
  ensure ((refilled.heapGet pair (.tupleSlot 0)).strLits.mergeSort (· ≤ ·) == ["a", "b"])
    s!"the pair's keys are {(refilled.heapGet pair (.tupleSlot 0)).strLits}"
  ensure (Tag.tint ∈ (elemOf refilled (V [.ttuple] [pair])).tags)
    "the elements of a pair lost the value it was made with"
  let elsewhere := made.storeLiteralKey other "a" (V [.tstr]) true
  ensure (slot elsewhere 1 == [.tint]) s!"a write into another dict changed the pair: {reprStr (slot elsewhere 1)}"
  let unlinked := (made.heapDel d .itemPairs).storeLiteralKey d "a" (V [.tstr]) true
  ensure (slot unlinked 1 == [.tint]) s!"a write changed a tuple that the dict doesn't name: {reprStr (slot unlinked 1)}"
  -- A weak write that adds nothing to the dict's cell, which already holds the value from a path
  -- where the pair didn't exist, still reaches the pair.
  let covered := (made.storeLiteralKey d "a" ((V [.tint]).join (V [.tfloat])) true |>.heapSet pair
    (.tupleSlot 1) (V [.tint])).storeLiteralKey d "a" (V [.tfloat]) false
  ensure (Tag.tfloat ∈ slot covered 1)
    s!"a write that the dict's cell covers missed the pair: {reprStr (slot covered 1)}"

/-- Joining two raised flows in one pass (`RaisedFlow.join`) gives what adding the second flow's
cases one by one gives (`RaisedFlow.add`): the cases of the first flow in order, each case of the
second merged into every case of the same class and raise site, and the others after them in
order, also when a flow holds a class and site twice, and also when the second flow has one, two
or three cases. A flow's classes in one pass (`RaisedFlow.classes`) are what inserting them one
by one gives. -/
def testRaisedJoin : IO Unit := do
  let at_ (k : Nat) : Pos := ⟨NodeId.root.child k, k, 0⟩
  let st (k : Nat) := AState.empty.envSet s!"x{k}" (V [.tint])
  let case (cls : String) (k : Nat) (v : AbsVal) : RaisedCase :=
    { cls, value := v, state := st k, origin := at_ k }
  let left : RaisedFlow := { cases := [case "KeyError" 1 (V [.tint]), case "TypeError" 2 (V [.tstr]),
    case "KeyError" 3 (V [.tnone]), case "KeyError" 1 (V [.tbool])] }
  let right : RaisedFlow := { cases := [case "KeyError" 3 (V [.tstr]), case "ValueError" 4 (V [.tint]),
    case "KeyError" 1 (V [.tfloat]), case "ValueError" 4 (V [.tnone]), case "KeyError" 5 (V [.tint])] }
  let take (k : Nat) : RaisedFlow := { cases := right.cases.take k }
  for (a, b) in [(left, right), (right, left), ({}, right), (left, {}), (left, left),
      (left, take 1), (left, take 2), (left, take 3)] do
    let fast := RaisedFlow.join a b
    let slow := b.cases.foldl RaisedFlow.add a
    ensure (reprStr fast.cases == reprStr slow.cases)
      s!"one-pass join differs: {reprStr fast.cases} against {reprStr slow.cases}"
    -- The classes of a flow, also when it holds a class twice.
    let flow := RaisedFlow.join a b
    ensure (flow.classes == flow.cases.foldr (fun raised out => Fset.insert raised.cls out) [])
      s!"one-pass classes differ: {flow.classes}"

/-- Recording a call's raises in one update (`resCaseRaises`) gives the residual that recording each
in turn gives (`resCase`): on a site without a residual, on one of another kind, and on one of the
same kind that already records one of the classes. -/
def testResCaseRaises : IO Unit := do
  let classes := ["KeyError", "TypeError", "ValueError"]
  let shape (c : Actx) : String :=
    match c.residualMap[position.id]? with
    | none => "none"
    | some r =>
      let slices := (r.perCtx.toList.map fun (k, slice) => (k, reprStr slice)).mergeSort
        (fun a b => a.1 < b.1)
      reprStr (r.kind, r.ord, r.cases, r.steps, r.errors, r.reached, slices, c.ordCtr,
        c.reportedErrors.toList.mergeSort (· < ·))
  let befores : List (M Unit) := [pure (),
    resCase position "other" "d" "t" "x",
    resCase position "call" "d" "t" "!TypeError"]
  for before in befores do
    let (_, one) := (do before; classes.forM fun cls => resCase position "call" "d" "t" s!"!{cls}"
      : M Unit).run { policy := Policy.audit }
    let (_, batch) := (do before; resCaseRaises position "call" "d" "t" classes
      : M Unit).run { policy := Policy.audit }
    ensure (shape one == shape batch)
      s!"one update records {shape batch}, one at a time records {shape one}"

/-- The materialization cap: once it is spent, the run counts as out of budget. -/
def testSpendMaterialize : IO Unit := do
  let (results, context) := (do
      let a ← spendMaterialize
      let b ← spendMaterialize
      pure [a, b] : M (List Bool)).run { policy := Policy.audit, materializeBudget := 1 }
  ensure (results == [true, false]) s!"unexpected spends: {results}"
  ensure (context.budgetSpent && context.budget == 0 && context.materializeBudget == 0)
    s!"unexpected budget state: spent {context.budgetSpent}, budget {context.budget}"

/-- A change of a dict's keys marks the iterators over it. A state without an iterator skips the
search for them, and a join and an allocation keep the knowledge that an iterator exists. -/
def testKeysChanged : IO Unit := do
  let d : Loc := ⟨1, .dict, true⟩
  let iterator : Loc := ⟨2, .gen, true⟩
  let plain := AState.empty.heapSet d .dictKeys (V [.tstr])
  ensure (!plain.hasIterators && plain.heap.size == 1) "a dict write without an iterator marks something"
  let walking := (AState.empty.heapSet iterator .iteratorSource (V [.tdict] [d])).join AState.empty
  ensure walking.hasIterators "a join forgets the iterator"
  ensure (walking.heapGet iterator .keysChanged).isBot "a fresh iterator is marked"
  let changed := walking.heapSet d .dictKeys (V [.tstr])
  ensure (!(changed.heapGet iterator .keysChanged).isBot) "a change of the keys isn't marked"
  -- A second allocation at one site folds the first block into its summary (`foldRecent`), as
  -- a list made in a loop body does, and a later change of the keys still marks the iterator.
  let site : NodeId := NodeId.root.child 7
  let (_, once, _) := allocate walking site .list []
  let (_, twice, _) := allocate once site .list []
  ensure twice.hasIterators "an allocation forgets the iterator"
  let changedAfter := twice.heapSet d .dictKeys (V [.tstr])
  ensure (!(changedAfter.heapGet iterator .keysChanged).isBot)
    "a change of the keys after an allocation isn't marked"

/-- A cell keeps at most `litCap` literals of one tag: a write of more opens the tag, and keeps
the literals of the other tags. A weak join that adds nothing to a cell keeps the cell, and
still marks the iterators over the dict when the key may be added. -/
def testLiteralCap : IO Unit := do
  let d : Loc := ⟨1, .dict, true⟩
  let ints := fun n => (List.range n).foldl (fun v i => v.join (litV (.lint i))) AbsVal.bot
  let few := (AState.empty.heapSet d .dictValues (ints 16)).heapGet d .dictValues
  ensure (few.intLits.length == 16 && !few.intOpen) s!"16 literals are capped: {repr few}"
  let many := AState.empty.heapSet d .dictValues ((ints 17).join (strLitV "a"))
  let capped := many.heapGet d .dictValues
  ensure (capped.intLits == [] && capped.intOpen && capped.strLits == ["a"] && !capped.strOpen)
    s!"unexpected capped value: {repr capped}"
  let joined := (many.heapJoin d .dictValues (litV (.lint 3))).heapGet d .dictValues
  ensure (joined.lits == capped.lits && joined.tags == capped.tags)
    s!"a join that adds nothing changes the cell: {repr joined}"
  let iterator : Loc := ⟨2, .gen, true⟩
  let maybe := (V [.tint]).join (V [.tmissing])
  let walking := (AState.empty.heapSet d (.literalKey "k") maybe).heapSet iterator
    .iteratorSource (V [.tdict] [d])
  ensure (walking.heapGet iterator .keysChanged).isBot "a fresh iterator is marked"
  let stored := walking.heapJoin d (.literalKey "k") (V [.tint])
  ensure ((stored.heapGet d (.literalKey "k")).tags == maybe.tags)
    "a join that adds nothing changes the key's cell"
  ensure (!(stored.heapGet iterator .keysChanged).isBot)
    "a store that may add the key doesn't mark the iterator"

def runAll : IO Unit := do
  testSpendOn
  testKeysChanged
  testLiteralCap
  testSpendMaterialize
  testObligationsByDetail
  testResultJoinsContexts
  testFinished
  testAliasPairs
  testExactClasses
  testSpendPasses
  testOnePassScans
  testOnePassCallers
  testItemPairs
  testRaisedJoin
  testResCaseRaises
  IO.println "Bookkeeping tests passed"

end StrataPython.Admission.PyLateV0.Tests.Bookkeeping
