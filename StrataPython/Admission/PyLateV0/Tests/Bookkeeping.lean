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
keeps its own. -/
def testResultJoinsContexts : IO Unit := do
  let (_, context) := (do
      resCase position "call" ".copy(..)" "list" "builtin list.copy"
      modify fun c => { c with ctxStack := ["h@1"] }
      resResult position (V [.tlist])
      modify fun c => { c with ctxStack := ["h@2"] }
      resResult position (V [.tdict]) : M Unit).run
    { policy := Policy.audit }
  let some (_, residual) := context.residuals.find? (·.1 == position.id)
    | throw (IO.userError "no residual at the site")
  ensure (residual.result.tags == ((V [.tlist]).join (V [.tdict])).tags)
    s!"the site's result is not the join of its contexts: {repr residual.result.tags}"
  let slices := residual.perCtx.map fun (label, slice) => (label, slice.result.tags)
  -- The case row was recorded at module level, which has no result.
  ensure (slices == [("module", []), ("h@1", [Tag.tlist]), ("h@2", [Tag.tdict])])
    s!"unexpected per-context results: {repr slices}"

/-- Which parameters, and objects inside them, may be the same object. -/
def testAliasPairs : IO Unit := do
  let d : Loc := ⟨1, .dict, true⟩
  let s : Loc := ⟨2, .set, true⟩
  ensure (aliasPairs {} [("d", V [.tdict] [d]), ("s", V [.tset] [s])] == (#[], false))
    "a dict and a set can't be the same object"
  let a : Loc := ⟨3, .obj "A", true⟩
  let b : Loc := ⟨4, .obj "B", true⟩
  ensure (aliasPairs {} [("a", V [.tobj "A"] [a]), ("b", V [.tobj "B"] [b])] == (#[("a", "b")], false))
    "two user classes may share a subclass"
  let x : Loc := ⟨5, .obj "Box", true⟩
  let xa : Loc := ⟨6, .dict, true⟩
  let xb : Loc := ⟨7, .dict, true⟩
  let box := ((({} : AState).heapSet x (.field "a") (V [.tdict] [xa])).heapSet x (.field "b")
    (V [.tdict] [xb]))
  let pairs := aliasPairs box [("x", V [.tobj "Box"] [x])]
  ensure (pairs == (#[("x", "x.a"), ("x", "x.b"), ("x.a", "x.b")], false))
    s!"unexpected pairs inside one parameter: {pairs}"
  -- A tuple has an `elem` summary of its slots, as a materialized `tuple[dict, dict]` has.
  let p : Loc := ⟨8, .tuple, true⟩
  let st := (((({} : AState).heapSet p (.tupleSlot 0) (V [.tdict] [xa])).heapSet p (.tupleSlot 1)
    (V [.tdict] [xb])).heapSet p .elem (V [.tdict] [xa, xb]))
  let pairs := aliasPairs st [("p", V [.ttuple] [p])]
  ensure (pairs == (#[("p.t:0", "p.t:1")], false)) s!"unexpected pairs inside a tuple: {pairs}"
  -- Only the first two pairs are kept, and the third is reported as more.
  ensure ((aliasPairs box [("x", V [.tobj "Box"] [x])] 2) == (#[("x", "x.a"), ("x", "x.b")], true))
    "a pair beyond the kept ones isn't reported"

/-- Which classes a root's parameters are assumed to have exactly. -/
def testExactClasses : IO Unit := do
  ensure (exactClassesReached {} [V [.tbool], V [.tnone]] == []) "bool and None can't be subclassed"
  let x : Loc := ⟨9, .obj "Box", true⟩
  let st := ({} : AState).heapSet x (.field "n") (V [.tint])
  let classes := exactClassesReached st [V [.tobj "Box"] [x], V [.tstr]]
  ensure (classes == ["Box", "int", "str"]) s!"unexpected classes: {classes}"

def runAll : IO Unit := do
  testObligationsByDetail
  testResultJoinsContexts
  testAliasPairs
  testExactClasses
  IO.println "Bookkeeping tests passed"

end StrataPython.Admission.PyLateV0.Tests.Bookkeeping
