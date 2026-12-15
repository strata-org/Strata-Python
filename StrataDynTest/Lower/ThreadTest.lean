/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Core.Env
public import StrataDynTest.Lower.ToyEnv
public import StrataDyn.Lower.Frames
import StrataDynTest.Lower.ToyCore
import all StrataDyn.Lower.Pipeline
meta import StrataDynTest.Lower.ToyCore
meta import all StrataDyn.Lower.Pipeline
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Threading the heap

Each module is written over `CoreToy` (`StrataDynTest/Lower/ToyEnv.lean`) as the lowering writes
one, with its heap instructions, and gets what the target's policy asks of the lowered module, as
`lower` ends with it (`framedOf`, `Lower.policyFrames`): each exit of a body that keeps what its
frame says ended by its check; its cases are lowered and its block parameters demoted
(`Stage.cases`, `Stage.demote`), then it is threaded (`Stage.thread`), the threaded module
printed, and converted (`Lower.toCore`, the facts' functions offered as definable).  A function
with a body runs on Dyn's engine before threading, and after unless threading stated a
quantifier, which Dyn's engine does not run, and on Core's interpreter: each run must be seen to
do the same.

* The heap: each heap instruction as reads and writes of the field maps and the counter.
* A frame at a call of an extern: every object allocated before the call keeps each field that
  is not frozen, but the objects the frame names, and only where the frame's tests hold, the
  globals with them; no frame, no equation; a frozen field, none; an extern's reference result
  allocated after the call.
* A checked frame: the lowering ends each exit of a function with a body and an empty frame with
  `core.kept`, in a loop and an error's too, and of a function with a body and no frame that
  makes objects and that something calls with `core.keptFrozen`; threading snapshots the state
  where the function starts and asserts the frame in each check's place, as a fault, each under
  its exit, with the counter not below where it started and each frozen global unchanged; its
  callers state it after each call, a recursive one too; a frozen field is in it; the frame is
  consumed.  A function with a body and no frame keeps the frozen fields, checked
  and stated the same way where something calls it, through edge blocks on a branch's arms.
* What a loop keeps: the objects it writes a field of, by name, excepted; a call of a function
  with a body that may write a field leaves the field without an invariant.  A frozen field is
  kept where the loop makes objects, in place or by a call of a function with an empty frame; a
  global, where the loop writes it only by calls of such a function.  A loop's blocks hold
  every block of mainline's natural loops of its head.
* The havoc of the state, the invariant an entry assumes, and the functions of the facts about
  references, which are named apart from the module's functions; labels of its own named apart
  from the module's.
* A reference carried by a block parameter, through a join, a loop and a fragment of more than
  one block: demotion's placeholder threads, converts and runs.
* Refusals, each compared structurally beside an accepted twin that differs in the one feature:
  a module that writes the counter or reads a field's map, makes a reference from an address
  (checked before demotion in the pipeline; for a separately demoted module the check also refuses
  demotion's placeholder), has ghosts, writes a frozen global (threading, and the lowering itself),
  writes a frozen field of an object the function does not make, has a body with a `writes` frame
  that is not written empty, whose exits do not check it or with a check elsewhere, or with an
  empty one calling a function whose frame is not (an unframed body, an extern whose frame names an
  object; a code constant only held is no call), calling a code pointer or returning from a
  branch's arm (through `Stage.unforged`), or `core.allocated` not assumed or in a contract, or, on
  a target without a counter, havocs the state in a binder's region; a clause that reads at the
  call what that state does not name, which the
  conversion to Core refuses; and case lowering's and demotion's, as the chain's stages.
-/

namespace Strata.Dyn.ThreadTest

open Strata.Dyn.ToyCore
open Strata.Dyn.LowerTest

public section

/-- The toy policy with the field of a `Cell` frozen. -/
def frozenCell : Core.Policy :=
  { toyPolicy with objects := toyPolicy.objects.map fun o =>
      if o.name == "Cell" then { o with frozen := #["value"] } else o }

-- The toy target under it.
#dyn_core_env CoreFrozenCell for LowerTest.Toy (policy := frozenCell)

end

/-- The toy policy without objects, so without an allocation counter, and without globals. -/
def scalar : Core.Policy := { toyPolicy with objects := #[], globals := #[] }

#dyn_core_env CoreScalar for LowerTest.Toy (policy := scalar)

/-- `m`, written over its target as the lowering writes a module, with what the target's policy
asks of it, as `lower` ends with it (`Lower.policyFrames`, `Lower.checkExits`): each exit of a body
that keeps what its frame says checked. -/
public def framedOf {tgt : Env Unit} [base ≼ tgt] [Core.Vocab.env ≼ tgt] [Core.Target tgt]
    {α : Type} (m : Module tgt α) : Except String (Module tgt α) := do
  let checks := Lower.policyFrames m.raw
  let framed (fn : Func tgt α) : Func tgt α := (checks[fn.name]?).elim fn (Lower.checkExits · fn)
  let raw : Module.Raw tgt α := { m.raw with funcs := m.raw.funcs.map framed }
  raw.check.mapError fun names => s!"not well formed: {names.map (·.escaped)}"

/-- The module `m` with what the target's policy asks of it (`framedOf`), its cases lowered,
demoted and threaded under its target's policy, `entries` its entries. -/
private def threadOf {tgt : Env Unit} [base ≼ tgt] [Core.Vocab.env ≼ tgt] [Core.Target tgt]
    (m : Module tgt Info) (entries : List String := []) :
    Except String (Lower.Threading tgt (Core.Supplied Info)) := do
  let demoted ← ((Lower.Stage.of (← framedOf (← sourced m))).cases >>= (·.demote)).mapError toString
  (demoted.thread (offered entries)).mapError toString

/-- Read `text` over `tgt`, thread it, print the lines of the threaded module `shown` holds of and
the facts' functions, convert it, say whether its Core program reads back, and then run `after`
on the module read, the threaded one and the conversion. -/
private def threadsOver (tgt : Env Unit) [base ≼ tgt] [Core.Vocab.env ≼ tgt] [Core.Target tgt]
    (text : String) (entries : List String := []) (shown : String → Bool := fun _ => true)
    (after : Module tgt Info → Lower.Threading tgt (Core.Supplied Info) → Converted Info → IO Unit :=
      fun _ _ _ => pure ()) : IO Unit := do
  match (← Module.read tgt text "toy.dyn").mapError toString with
  | .error e => IO.println e
  | .ok m =>
    match threadOf m entries with
    | .error e => IO.println e
    | .ok t =>
      for line in (toString t.stage.module).splitOn "\n" do
        if shown line then IO.println line
      IO.println s!"facts: {t.facts.toList.map (·.escaped)}"
      match ToyCore.premised (t.toCore (onlyUsedTypes := true)) with
      | .error e => IO.println s!"core: {e}"
      | .ok c =>
        IO.println s!"core round trip: {← roundTrip c.program}"
        after m t c

/-- `threadsOver` the toy target, running each `(f, inputs)` of `runs`: the module before
threading on Dyn's engine against Core's interpreter, and the module after it too unless it
states a quantifier, which does not execute on Dyn's engine. -/
private def threads (text : String) (entries : List String := [])
    (runs : List (String × Array Input) := []) (shown : String → Bool := fun _ => true)
    (threadedRuns : Bool := true) : IO Unit :=
  threadsOver CoreToy.env text entries shown fun m t c => do
    for (f, inputs) in runs do
      runBoth m c f inputs
      if threadedRuns then runBoth t.stage.module c f inputs

/-- Fail unless threading refuses `refused` for `reason`, printing the refusal, and threads
`twin`, each with what the target's policy asks of it (`framedOf`), but `refused` only if
`framedRefused`: as threading takes a module the chain did not make.  Threading's premise that
the module makes no reference from an address is decided before demotion (`Stage.demote`), and
refused there for threading's reason. -/
private def threadTwins (refused twin : String) (reason : Lower.Thread.Reason)
    (tgt : Env Unit := CoreToy.env) [base ≼ tgt] [Core.Vocab.env ≼ tgt] [Core.Target tgt]
    (framedRefused : Bool := true) : IO Unit := do
  let verdict (text : String) (framed : Bool) :
      IO (Except String (Except (Lower.Located Lower.Thread.Reason) Unit)) := do
    match (← Module.read tgt text "toy.dyn").mapError toString with
    | .error e => return .error e
    | .ok m =>
      let .ok m := sourced m | return .error "not well formed"
      let .ok m := if framed then framedOf m else pure m | return .error "refused by its frames"
      return match (Lower.Stage.of m).cases >>= (·.demote) with
      | .error e@{ reason := .thread r, .. } => .ok (.error { e with reason := r })
      | .error e => .error s!"not demoted: {e}"
      | .ok demoted => .ok ((demoted.thread).map fun _ => ())
  match ← verdict refused framedRefused with
  | .ok (.error e) =>
    unless e.reason == reason do throw (.userError s!"refused for another reason: {e}")
    IO.println e
  | .ok (.ok ()) => throw (.userError "not refused")
  | .error e => throw (.userError e)
  match ← verdict twin true with
  | .ok (.ok ()) => pure ()
  | .ok (.error e) => throw (.userError s!"the twin is refused: {e}")
  | .error e => throw (.userError e)

/-! ## The heap -/

private def heap := "module toy {
  func @toy.get(%c.0 : core.Cell) -> base.Int {
    entry.0(%c.0 : core.Cell):
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.0)
  }
  func @toy.put(%c.0 : core.Cell, %v.0 : base.Int) -> base.Unit {
    entry.0(%c.0 : core.Cell, %v.0 : base.Int):
      %u.0 : base.Unit = core.heapSet_Cell_value(%c.0, %v.0)
      ret(%u.0)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %c.0 : core.Cell = core.heapNew_Cell
      %other.0 : core.Cell = core.heapNew_Cell
      %l.0 : core.List = core.heapNew_List
      %u.0 : base.Unit = base.callCode[[core.Cell, base.Int], base.Unit](@toy.put, %c.0, %x.0)
      jump ^read.0()
    read.0():
      %y.0 : base.Int = base.callCode[[core.Cell], base.Int](@toy.get, %c.0)
      %z.0 : base.Int = core.heapGet_Cell_value(%other.0)
      %s.0 : base.Sequence(base.Int) = core.heapGet_List_elems(%l.0)
      %s.1 : base.Sequence(base.Int) = core.seqBuild[base.Int](%s.0, %y.0)
      %seven.0 : base.Int = const 7
      %s.2 : base.Sequence(base.Int) = core.seqBuild[base.Int](%s.1, %seven.0)
      %u.1 : base.Unit = core.heapSet_List_elems(%l.0, %s.2)
      %m.0 : core.Map(base.String, base.Bool) = core.heapGet_List_marks(%l.0)
      %k.0 : base.String = const \"seen\"
      %m.1 : core.Map(base.String, base.Bool) = core.mapUpdate[base.String, base.Bool](%m.0, %k.0, true)
      %u.2 : base.Unit = core.heapSet_List_marks(%l.0, %m.1)
      %n.0 : base.Int = core.varGet_count
      %one.0 : base.Int = const 1
      %n.1 : base.Int = core.add(%n.0, %one.0)
      %u.3 : base.Unit = core.varSet_count(%n.1)
      %t.0 : base.Sequence(base.Int) = core.heapGet_List_elems(%l.0)
      %zero.0 : base.Int = const 0
      %e.0 : base.Int = core.seqSelect[base.Int](%t.0, %zero.0)
      %e.1 : base.Int = core.seqSelect[base.Int](%t.0, %one.0)
      %len.0 : base.Int = core.seqLength[base.Int](%t.0)
      %m.2 : core.Map(base.String, base.Bool) = core.heapGet_List_marks(%l.0)
      %seen.0 : base.Bool = core.mapSelect[base.String, base.Bool](%m.2, %k.0)
      %fresh.0 : base.Bool = core.eq(%z.0, %zero.0)
      %ok.0 : base.Bool = core.boolAnd(%seen.0, %fresh.0)
      %u.4 : base.Unit = core.assertFault(%ok.0)
      %count.0 : base.Int = core.varGet_count
      %a.0 : base.Int = core.add(%e.0, %e.1)
      %a.1 : base.Int = core.add(%a.0, %len.0)
      %a.2 : base.Int = core.add(%a.1, %count.0)
      %a.3 : base.Int = core.add(%a.2, %one.0)
      ret(%a.3)
  }
  func @toy.fresh(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %l.0 : core.List = core.heapNew_List
      %s.0 : base.Sequence(base.Int) = core.heapGet_List_elems(%l.0)
      %len.0 : base.Int = core.seqLength[base.Int](%s.0)
      %m.0 : core.Map(base.String, base.Bool) = core.heapGet_List_marks(%l.0)
      %k.0 : base.String = const \"seen\"
      %seen.0 : base.Bool = core.mapSelect[base.String, base.Bool](%m.0, %k.0)
      %no.0 : base.Bool = core.boolNot(%seen.0)
      %u.0 : base.Unit = core.assertFault(%no.0)
      %e.0 : base.Int = core.seqSelect[base.Int](%s.0, %x.0)
      ret(%len.0)
  }
}"


/--
info: module toy {
  func @toy.get(%c.0 : core.Cell) -> base.Int {
    entry.0(%c.0 : core.Cell):
      %Cell_value.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.0, %c.0)
      ret(%v.0)
  }
  func @toy.put(%c.0 : core.Cell, %v.0 : base.Int) -> base.Unit {
    entry.0(%c.0 : core.Cell, %v.0 : base.Int):
      %Cell_value.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.1 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.0, %c.0, %v.0)
      %u.0 : base.Unit = core.varSet_Cell_value(%Cell_value.1)
      ret(%u.0)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %next.0 : base.Int = core.varGet_next
      %c.0 : core.Cell = core.refCell(%next.0)
      %next.1 : base.Int = core.add(%next.0, 1)
      %u.5 : base.Unit = core.varSet_next(%next.1)
      %Cell_value.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.1 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.0, %c.0, 0)
      %u.6 : base.Unit = core.varSet_Cell_value(%Cell_value.1)
      %next.2 : base.Int = core.varGet_next
      %other.0 : core.Cell = core.refCell(%next.2)
      %next.3 : base.Int = core.add(%next.2, 1)
      %u.7 : base.Unit = core.varSet_next(%next.3)
      %Cell_value.2 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.3 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.2, %other.0, 0)
      %u.8 : base.Unit = core.varSet_Cell_value(%Cell_value.3)
      %next.4 : base.Int = core.varGet_next
      %l.0 : core.List = core.refList(%next.4)
      %next.5 : base.Int = core.add(%next.4, 1)
      %u.9 : base.Unit = core.varSet_next(%next.5)
      %List_elems.0 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %init.2 : base.Sequence(base.Int) = core.seqEmpty[base.Int]
      %List_elems.1 : core.Map(core.List, base.Sequence(base.Int)) = core.mapUpdate[core.List, base.Sequence(base.Int)](%List_elems.0, %l.0, %init.2)
      %u.10 : base.Unit = core.varSet_List_elems(%List_elems.1)
      %List_marks.0 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %init.4 : core.Map(base.String, base.Bool) = core.mapConst_String[base.Bool](false)
      %List_marks.1 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.mapUpdate[core.List, core.Map(base.String, base.Bool)](%List_marks.0, %l.0, %init.4)
      %u.11 : base.Unit = core.varSet_List_marks(%List_marks.1)
      %u.0 : base.Unit = base.callCode[[core.Cell, base.Int], base.Unit](@toy.put, %c.0, %x.0)
      jump ^read.0()
    read.0():
      %y.0 : base.Int = base.callCode[[core.Cell], base.Int](@toy.get, %c.0)
      %Cell_value.4 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %z.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.4, %other.0)
      %List_elems.2 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %s.0 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%List_elems.2, %l.0)
      %s.1 : base.Sequence(base.Int) = core.seqBuild[base.Int](%s.0, %y.0)
      %s.2 : base.Sequence(base.Int) = core.seqBuild[base.Int](%s.1, 7)
      %List_elems.3 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %List_elems.4 : core.Map(core.List, base.Sequence(base.Int)) = core.mapUpdate[core.List, base.Sequence(base.Int)](%List_elems.3, %l.0, %s.2)
      %u.1 : base.Unit = core.varSet_List_elems(%List_elems.4)
      %List_marks.2 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %m.0 : core.Map(base.String, base.Bool) = core.mapSelect[core.List, core.Map(base.String, base.Bool)](%List_marks.2, %l.0)
      %m.1 : core.Map(base.String, base.Bool) = core.mapUpdate[base.String, base.Bool](%m.0, "seen", true)
      %List_marks.3 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %List_marks.4 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.mapUpdate[core.List, core.Map(base.String, base.Bool)](%List_marks.3, %l.0, %m.1)
      %u.2 : base.Unit = core.varSet_List_marks(%List_marks.4)
      %n.0 : base.Int = core.varGet_count
      %n.1 : base.Int = core.add(%n.0, 1)
      %u.3 : base.Unit = core.varSet_count(%n.1)
      %List_elems.5 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %t.0 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%List_elems.5, %l.0)
      %e.0 : base.Int = core.seqSelect[base.Int](%t.0, 0)
      %e.1 : base.Int = core.seqSelect[base.Int](%t.0, 1)
      %len.0 : base.Int = core.seqLength[base.Int](%t.0)
      %List_marks.5 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %m.2 : core.Map(base.String, base.Bool) = core.mapSelect[core.List, core.Map(base.String, base.Bool)](%List_marks.5, %l.0)
      %seen.0 : base.Bool = core.mapSelect[base.String, base.Bool](%m.2, "seen")
      %fresh.0 : base.Bool = core.eq(%z.0, 0)
      %ok.0 : base.Bool = core.boolAnd(%seen.0, %fresh.0)
      %u.4 : base.Unit = core.assertFault(%ok.0)
      %count.0 : base.Int = core.varGet_count
      %a.0 : base.Int = core.add(%e.0, %e.1)
      %a.1 : base.Int = core.add(%a.0, %len.0)
      %a.2 : base.Int = core.add(%a.1, %count.0)
      %a.3 : base.Int = core.add(%a.2, 1)
      ret(%a.3)
  }
  func @toy.fresh(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %next.0 : base.Int = core.varGet_next
      %l.0 : core.List = core.refList(%next.0)
      %next.1 : base.Int = core.add(%next.0, 1)
      %u.1 : base.Unit = core.varSet_next(%next.1)
      %List_elems.0 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %init.0 : base.Sequence(base.Int) = core.seqEmpty[base.Int]
      %List_elems.1 : core.Map(core.List, base.Sequence(base.Int)) = core.mapUpdate[core.List, base.Sequence(base.Int)](%List_elems.0, %l.0, %init.0)
      %u.2 : base.Unit = core.varSet_List_elems(%List_elems.1)
      %List_marks.0 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %init.2 : core.Map(base.String, base.Bool) = core.mapConst_String[base.Bool](false)
      %List_marks.1 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.mapUpdate[core.List, core.Map(base.String, base.Bool)](%List_marks.0, %l.0, %init.2)
      %u.3 : base.Unit = core.varSet_List_marks(%List_marks.1)
      %List_elems.2 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %s.0 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%List_elems.2, %l.0)
      %len.0 : base.Int = core.seqLength[base.Int](%s.0)
      %List_marks.2 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %m.0 : core.Map(base.String, base.Bool) = core.mapSelect[core.List, core.Map(base.String, base.Bool)](%List_marks.2, %l.0)
      %seen.0 : base.Bool = core.mapSelect[base.String, base.Bool](%m.0, "seen")
      %no.0 : base.Bool = core.boolNot(%seen.0)
      %u.0 : base.Unit = core.assertFault(%no.0)
      %e.0 : base.Int = core.seqSelect[base.Int](%s.0, %x.0)
      ret(%len.0)
  }
}

facts: []
core round trip: same text
main(3): dyn returned 14, core returned 14
main(3): dyn returned 14, core returned 14
main(int.neg(5)): dyn returned 6, core returned 6
main(int.neg(5)): dyn returned 6, core returned 6
fresh(0): dyn failed fault, core failed fault
fresh(0): dyn failed fault, core failed fault
-/
#guard_msgs in
#eval threads heap (runs := [("main", #[.int 3]), ("main", #[.int (-5)]), ("fresh", #[.int 0])])

/-! ## A frame at a call

`touch` writes only its cell's field: after a call of it every cell allocated before keeps its
field but `c`'s.  Without the frame it may write anything, and only the counter is known not to
have gone down. -/

private def framed (frame : String) := s!"module toy \{
  extern func @toy.touch(%c.0 : core.Cell) -> base.Unit{frame}
  func @toy.main(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      %c.0 : core.Cell = core.heapNew_Cell
      %d.0 : core.Cell = core.heapNew_Cell
      %u.0 : base.Unit = core.heapSet_Cell_value(%d.0, %x.0)
      %u.1 : base.Unit = base.callCode[[core.Cell], base.Unit](@toy.touch, %c.0)
      %v.0 : base.Int = core.heapGet_Cell_value(%d.0)
      ret(%v.0)
  }
}"

private def cellFrame := "
    writes({
      frame.0():
        %loc.0 : base.Loc = core.objLoc[core.Cell](%c.0)
        ret(%loc.0)
    })"

/--
info: module toy {
  extern func @toy.touch(%c.0 : core.Cell) -> base.Unit
    writes({
      frame.0():
        %loc.0 : base.Loc = core.objLoc[core.Cell](%c.0)
        ret(%loc.0)
    })
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %next.0 : base.Int = core.varGet_next
      %c.0 : core.Cell = core.refCell(%next.0)
      %next.1 : base.Int = core.add(%next.0, 1)
      %u.2 : base.Unit = core.varSet_next(%next.1)
      %Cell_value.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.1 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.0, %c.0, 0)
      %u.3 : base.Unit = core.varSet_Cell_value(%Cell_value.1)
      %next.2 : base.Int = core.varGet_next
      %d.0 : core.Cell = core.refCell(%next.2)
      %next.3 : base.Int = core.add(%next.2, 1)
      %u.4 : base.Unit = core.varSet_next(%next.3)
      %Cell_value.2 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.3 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.2, %d.0, 0)
      %u.5 : base.Unit = core.varSet_Cell_value(%Cell_value.3)
      %Cell_value.4 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.5 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.4, %d.0, %x.0)
      %u.0 : base.Unit = core.varSet_Cell_value(%Cell_value.5)
      %next.4 : base.Int = core.varGet_next
      %Cell_value.6 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %List_elems.0 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %List_marks.0 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %u.1 : base.Unit = base.callCode[[core.Cell], base.Unit](@toy.touch, %c.0)
      %next.5 : base.Int = core.varGet_next
      %grown.0 : base.Bool = core.le(%next.4, %next.5)
      %next.reply.0 : base.Unit = core.assumeSpecification(%grown.0)
      %Cell_value.7 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %forallInt.0 : base.Bool = core.forallInt {
        every.0(%index.0 : base.Int):
          %from.0 : base.Bool = core.le(0, %index.0)
          %under.0 : base.Bool = core.lt(%index.0, %next.4)
          %allocated.0 : base.Bool = core.boolAnd(%from.0, %under.0)
          %ref.0 : core.Cell = core.refCell(%index.0)
          %now.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.7, %ref.0)
          %was.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.6, %ref.0)
          %same.0 : base.Bool = core.same[base.Int](%now.0, %was.0)
          %later.0 : base.Bool = core.boolNot(%allocated.0)
          %kept.0 : base.Bool = core.boolOr(%later.0, %same.0)
          %named.0 : base.Bool = core.same[core.Cell](%ref.0, %c.0)
          %excepted.0 : base.Bool = core.boolOr(%named.0, %kept.0)
          ret(%excepted.0)
      }
      %Cell_value.frame.0 : base.Unit = core.assumeSpecification(%forallInt.0)
      %List_elems.1 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %forallInt.1 : base.Bool = core.forallInt {
        every.1(%index.1 : base.Int):
          %from.1 : base.Bool = core.le(0, %index.1)
          %under.1 : base.Bool = core.lt(%index.1, %next.4)
          %allocated.1 : base.Bool = core.boolAnd(%from.1, %under.1)
          %ref.1 : core.List = core.refList(%index.1)
          %now.1 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%List_elems.1, %ref.1)
          %was.1 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%List_elems.0, %ref.1)
          %same.1 : base.Bool = core.same[base.Sequence(base.Int)](%now.1, %was.1)
          %later.1 : base.Bool = core.boolNot(%allocated.1)
          %kept.1 : base.Bool = core.boolOr(%later.1, %same.1)
          ret(%kept.1)
      }
      %List_elems.frame.0 : base.Unit = core.assumeSpecification(%forallInt.1)
      %List_marks.1 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %forallInt.2 : base.Bool = core.forallInt {
        every.2(%index.2 : base.Int):
          %from.2 : base.Bool = core.le(0, %index.2)
          %under.2 : base.Bool = core.lt(%index.2, %next.4)
          %allocated.2 : base.Bool = core.boolAnd(%from.2, %under.2)
          %ref.2 : core.List = core.refList(%index.2)
          %now.2 : core.Map(base.String, base.Bool) = core.mapSelect[core.List, core.Map(base.String, base.Bool)](%List_marks.1, %ref.2)
          %was.2 : core.Map(base.String, base.Bool) = core.mapSelect[core.List, core.Map(base.String, base.Bool)](%List_marks.0, %ref.2)
          %same.2 : base.Bool = core.same[core.Map(base.String, base.Bool)](%now.2, %was.2)
          %later.2 : base.Bool = core.boolNot(%allocated.2)
          %kept.2 : base.Bool = core.boolOr(%later.2, %same.2)
          ret(%kept.2)
      }
      %List_marks.frame.0 : base.Unit = core.assumeSpecification(%forallInt.2)
      %Cell_value.8 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.8, %d.0)
      ret(%v.0)
  }
}

facts: []
core round trip: same text
-/
#guard_msgs in
#eval threads (framed cellFrame)

/--
info:       %next.reply.0 : base.Unit = core.assumeSpecification(%grown.0)
facts: []
core round trip: same text
-/
#guard_msgs in
#eval threads (framed "") (shown := fun l => (l.splitOn "core.assume").length > 1)

/-- The lines of a threaded module that state something after a call. -/
private def stating (l : String) : Bool :=
  (l.splitOn "core.assume").length > 1

-- A frame defined only where `v` is an integer: each field's equation and the global's, which
-- such a frame does not name, hold only there.  The global's is shown whole: its guard implies
-- that its value after the call is its value before.
/--
info: touch:
      %count.0 : base.Int = core.varGet_count
      %u.1 : base.Unit = base.callCode[[core.Value, core.Cell], base.Unit](@toy.touch, %v.0, %c.0)
      %defined.0 : base.Bool = core.isInteger(%v.0)
      %next.reply.0 : base.Unit = core.assumeSpecification(%grown.0)
      %framed.0 : base.Bool = core.boolImplies(%defined.0, %forallInt.0)
      %Cell_value.frame.0 : base.Unit = core.assumeSpecification(%framed.0)
      %framed.1 : base.Bool = core.boolImplies(%defined.0, %forallInt.1)
      %List_elems.frame.0 : base.Unit = core.assumeSpecification(%framed.1)
      %framed.2 : base.Bool = core.boolImplies(%defined.0, %forallInt.2)
      %List_marks.frame.0 : base.Unit = core.assumeSpecification(%framed.2)
      %count.1 : base.Int = core.varGet_count
      %kept.3 : base.Bool = core.same[base.Int](%count.1, %count.0)
      %framed.3 : base.Bool = core.boolImplies(%defined.0, %kept.3)
      %count.frame.0 : base.Unit = core.assumeSpecification(%framed.3)
facts: []
core round trip: same text
-/
#guard_msgs in
#eval do
  IO.println "touch:"
  threads (s!"module toy \{
  extern func @toy.touch(%v.0 : core.Value, %c.0 : core.Cell) -> base.Unit
    writes(\{
      frame.0():
        %t.0 : base.Bool = core.isInteger(%v.0)
        %a.0 : base.Unit = core.assertFault(%t.0)
        %loc.0 : base.Loc = core.objLoc[core.Cell](%c.0)
        ret(%loc.0)
    })
  func @toy.main(%v.0 : core.Value) -> base.Int \{
    entry.0(%v.0 : core.Value):
      %c.0 : core.Cell = core.heapNew_Cell
      %u.1 : base.Unit = base.callCode[[core.Value, core.Cell], base.Unit](@toy.touch, %v.0, %c.0)
      ret(0)
  }
}") (shown := fun l => stating l || l.contains "count" || l.contains "%framed.3 " ||
    l.contains "%defined." || l.contains "base.callCode")

-- Under a frozen field, a call of an extern changes it at no cell that exists, the frame's named
-- one included: a premise, the extern's specification labelled `frozen`, as the frame's
-- equations of the other fields are.
/--
info:       %next.reply.0 : base.Unit = core.assumeSpecification(%grown.0)
      %List_elems.frame.0 : base.Unit = core.assumeSpecification(%forallInt.0)
      %List_marks.frame.0 : base.Unit = core.assumeSpecification(%forallInt.1)
      %Cell_value.frozen.0 : base.Unit = core.assumeSpecification(%forallInt.2)
facts: []
core round trip: same text
-/
#guard_msgs in
#eval threadsOver CoreFrozenCell.env (framed cellFrame) (shown := stating)

-- Under a frozen field, a havoc of the state, the policy's own summary of an operation, keeps the
-- field at every cell that exists and does not lower the counter: premises on the lowering's
-- word, of a havoc.
/--
info:       %next.havoc.0 : base.Unit = core.assumeLowering(%grown.0)
      %Cell_value.havoc.0 : base.Unit = core.assumeLowering(%forallInt.0)
facts: []
core round trip: same text
-/
#guard_msgs in
#eval threadsOver CoreFrozenCell.env "module toy {
  func @toy.havoc() -> base.Unit {
    entry.0():
      %u.0 : base.Unit = core.havocState
      ret(%u.0)
  }
}" (shown := stating)

/-- An extern `bump` whose own clause says its cell holds `7` after the call, and `main`, an
entry, which makes a cell, writes `5` to it, calls `bump` and asserts that the cell holds `6`. -/
private def bump := "module toy {
  extern func @toy.bump(%c.0 : core.Cell) -> base.Unit
    free ensures {
      post.0(%r.0 : base.Unit):
        %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
        %ok.0 : base.Bool = core.eq(%v.0, 7)
        ret(%ok.0)
    }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %c.0 : core.Cell = core.heapNew_Cell
      %five.0 : base.Int = const 5
      %u.0 : base.Unit = core.heapSet_Cell_value(%c.0, %five.0)
      %u.1 : base.Unit = base.callCode[[core.Cell], base.Unit](@toy.bump, %c.0)
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      %e.0 : base.Bool = core.eq(%v.0, 6)
      %a.0 : base.Unit = core.assertProperty(%e.0)
      ret(%v.0)
  }
}"

-- `bump`'s clause and the premise that the frozen field is kept contradict each other at `main`'s
-- cell, so a verifier proves what follows the call; both are what the program trusts, rows of its
-- statements table: `bump`'s free postcondition, and the frozen field kept, `bump`'s
-- specification at the call.
/--
info: facts: []
core round trip: same text
.toy.bump .toy.bump!specification@ensures.0: postcondition
.toy.main .toy.main!specification.next.reply#0: command
.toy.main .toy.main!specification.Cell_value.frozen#0: command
-/
#guard_msgs in
#eval threadsOver CoreFrozenCell.env bump (entries := ["main"]) (shown := fun _ => false)
  fun _ _ c => do
    for st in c.statements do
      if st.place == .postcondition || st.role matches .assumes .specification then
        IO.println s!"{st.procedure} {st.label}: {st.place.word}"

/-- `main` writes the frozen field of `cell`, after `between`. -/
private def frozenWrite (cell : String) (between : String := "") := s!"module toy \{
  extern func @toy.touch() -> base.Unit
  func @toy.main(%p.0 : core.Cell) -> base.Int \{
    entry.0(%p.0 : core.Cell):
      %c.0 : core.Cell = core.heapNew_Cell
      %five.0 : base.Int = const 5
{between}      %u.0 : base.Unit = core.heapSet_Cell_value({cell}, %five.0)
      ret(0)
  }
}"

-- A write of the frozen field at the parameter's cell, an object the function does not make, or
-- at a cell made before a call: refused, since each call of an extern takes the field of an
-- existing cell as kept.  At a cell the block just made, it threads.
/--
info: .toy.main:.entry#0:2: .core.heapSet_Cell_value writes a frozen field of an object the function does not make, which nothing may change
.toy.main:.entry#0:4: .core.heapSet_Cell_value writes a frozen field of an object other than one its block made before it with no call between
-/
#guard_msgs in
#eval do
  threadTwins (frozenWrite "%p.0") (frozenWrite "%c.0")
    (.frozenFieldWrite (nm ["core", "heapSet_Cell_value"])) (tgt := CoreFrozenCell.env)
  threadTwins (frozenWrite "%c.0" "      %t.0 : base.Unit = base.callCode[[], base.Unit](@toy.touch)\n")
    (frozenWrite "%c.0") (.frozenWrite (nm ["core", "heapSet_Cell_value"])) (tgt := CoreFrozenCell.env)

-- An extern returning a cell: after the call the cell is allocated.  (The call is past the entry
-- block, whose locals the conversion declares with an initial value, which a reference has not.)
/--
info:       %next.reply.0 : base.Unit = core.assumeSpecification(%grown.0)
      %allocated.reply.0 : base.Unit = core.assumeSpecification(%allocated.0)
facts: [.core.allocated_Cell]
core round trip: same text
-/
#guard_msgs in
#eval threads "module toy {
  extern func @toy.make() -> core.Cell
  func @toy.main() -> base.Int {
    entry.0():
      jump ^call.0()
    call.0():
      %c.0 : core.Cell = base.callCode[[], core.Cell](@toy.make)
      ret(0)
  }
}" (shown := stating)

-- A label of the module's own that threading would otherwise give a quantifier's block.
/--
info:       %next.reply.0 : base.Unit = core.assumeSpecification(%grown.0)
      %Cell_value.frame.0 : base.Unit = core.assumeSpecification(%forallInt.0)
      %List_elems.frame.0 : base.Unit = core.assumeSpecification(%forallInt.1)
      %List_marks.frame.0 : base.Unit = core.assumeSpecification(%forallInt.2)
facts: []
core round trip: same text
-/
#guard_msgs in
#eval threads ((framed cellFrame).replace "entry.0(" "every.0(") (shown := stating)

/-! ## A checked frame

A function with a body and an empty `writes` frame has it checked: it snapshots the counter and
the state an operation may change where it starts, and asserts at each exit that every object
allocated before then keeps each field, and each global its value; a caller states the frame
after each call, every global with the fields, and the frame is gone from the threaded module.
`keep` returns its argument's field, allocating a cell of its own, `put` writes its argument's
field; `main` reads its cell's field after the call. -/

private def checked (body : String) (ret : String := "base.Int") := s!"module toy \{
  func @toy.keep(%c.0 : core.Cell) -> {ret}
    writes() \{
    entry.0(%c.0 : core.Cell):
{body}  }
  func @toy.main(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      %d.0 : core.Cell = core.heapNew_Cell
      %u.0 : base.Unit = core.heapSet_Cell_value(%d.0, %x.0)
      %r.0 : {ret} = base.callCode[[core.Cell], {ret}](@toy.keep, %d.0)
      %v.0 : base.Int = core.heapGet_Cell_value(%d.0)
      ret(%v.0)
  }
}"

/-- `keep`'s body: a cell of its own made and written, its argument's field returned. -/
private def allocates := "      %n.0 : core.Cell = core.heapNew_Cell
      %u.1 : base.Unit = core.heapSet_Cell_value(%n.0, 5)
      %v.1 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.1)
"

/--
info: module toy {
  func @toy.keep(%c.0 : core.Cell) -> base.Int {
    entry.0(%c.0 : core.Cell):
      %next.2 : base.Int = core.varGet_next
      %Cell_value.5 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %List_elems.0 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %List_marks.0 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %count.0 : base.Int = core.varGet_count
      %next.0 : base.Int = core.varGet_next
      %n.0 : core.Cell = core.refCell(%next.0)
      %next.1 : base.Int = core.add(%next.0, 1)
      %u.2 : base.Unit = core.varSet_next(%next.1)
      %Cell_value.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.1 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.0, %n.0, 0)
      %u.3 : base.Unit = core.varSet_Cell_value(%Cell_value.1)
      %Cell_value.2 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.3 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.2, %n.0, 5)
      %u.1 : base.Unit = core.varSet_Cell_value(%Cell_value.3)
      %Cell_value.4 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %v.1 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.4, %c.0)
      %Cell_value.6 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %forallInt.0 : base.Bool = core.forallInt {
        every.0(%index.0 : base.Int):
          %from.0 : base.Bool = core.le(0, %index.0)
          %under.0 : base.Bool = core.lt(%index.0, %next.2)
          %allocated.0 : base.Bool = core.boolAnd(%from.0, %under.0)
          %ref.0 : core.Cell = core.refCell(%index.0)
          %now.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.6, %ref.0)
          %was.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.5, %ref.0)
          %same.0 : base.Bool = core.same[base.Int](%now.0, %was.0)
          %later.0 : base.Bool = core.boolNot(%allocated.0)
          %kept.0 : base.Bool = core.boolOr(%later.0, %same.0)
          ret(%kept.0)
      }
      %Cell_value.frame.0 : base.Unit = core.assertFault(%forallInt.0)
      %List_elems.1 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %forallInt.1 : base.Bool = core.forallInt {
        every.1(%index.1 : base.Int):
          %from.1 : base.Bool = core.le(0, %index.1)
          %under.1 : base.Bool = core.lt(%index.1, %next.2)
          %allocated.1 : base.Bool = core.boolAnd(%from.1, %under.1)
          %ref.1 : core.List = core.refList(%index.1)
          %now.1 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%List_elems.1, %ref.1)
          %was.1 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%List_elems.0, %ref.1)
          %same.1 : base.Bool = core.same[base.Sequence(base.Int)](%now.1, %was.1)
          %later.1 : base.Bool = core.boolNot(%allocated.1)
          %kept.1 : base.Bool = core.boolOr(%later.1, %same.1)
          ret(%kept.1)
      }
      %List_elems.frame.0 : base.Unit = core.assertFault(%forallInt.1)
      %List_marks.1 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %forallInt.2 : base.Bool = core.forallInt {
        every.2(%index.2 : base.Int):
          %from.2 : base.Bool = core.le(0, %index.2)
          %under.2 : base.Bool = core.lt(%index.2, %next.2)
          %allocated.2 : base.Bool = core.boolAnd(%from.2, %under.2)
          %ref.2 : core.List = core.refList(%index.2)
          %now.2 : core.Map(base.String, base.Bool) = core.mapSelect[core.List, core.Map(base.String, base.Bool)](%List_marks.1, %ref.2)
          %was.2 : core.Map(base.String, base.Bool) = core.mapSelect[core.List, core.Map(base.String, base.Bool)](%List_marks.0, %ref.2)
          %same.2 : base.Bool = core.same[core.Map(base.String, base.Bool)](%now.2, %was.2)
          %later.2 : base.Bool = core.boolNot(%allocated.2)
          %kept.2 : base.Bool = core.boolOr(%later.2, %same.2)
          ret(%kept.2)
      }
      %List_marks.frame.0 : base.Unit = core.assertFault(%forallInt.2)
      %count.1 : base.Int = core.varGet_count
      %kept.3 : base.Bool = core.same[base.Int](%count.1, %count.0)
      %count.frame.0 : base.Unit = core.assertFault(%kept.3)
      %next.3 : base.Int = core.varGet_next
      %grown.0 : base.Bool = core.le(%next.2, %next.3)
      %next.frame.0 : base.Unit = core.assertFault(%grown.0)
      %frame.0 : base.Unit = const unit
      ret(%v.1)
  }
  func @toy.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %next.0 : base.Int = core.varGet_next
      %d.0 : core.Cell = core.refCell(%next.0)
      %next.1 : base.Int = core.add(%next.0, 1)
      %u.1 : base.Unit = core.varSet_next(%next.1)
      %Cell_value.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.1 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.0, %d.0, 0)
      %u.2 : base.Unit = core.varSet_Cell_value(%Cell_value.1)
      %Cell_value.2 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.3 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.2, %d.0, %x.0)
      %u.0 : base.Unit = core.varSet_Cell_value(%Cell_value.3)
      %next.2 : base.Int = core.varGet_next
      %Cell_value.4 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %List_elems.0 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %List_marks.0 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %count.0 : base.Int = core.varGet_count
      %r.0 : base.Int = base.callCode[[core.Cell], base.Int](@toy.keep, %d.0)
      %next.3 : base.Int = core.varGet_next
      %grown.0 : base.Bool = core.le(%next.2, %next.3)
      %next.call.0 : base.Unit = core.assumeLowering(%grown.0)
      %Cell_value.5 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %forallInt.0 : base.Bool = core.forallInt {
        every.0(%index.0 : base.Int):
          %from.0 : base.Bool = core.le(0, %index.0)
          %under.0 : base.Bool = core.lt(%index.0, %next.2)
          %allocated.0 : base.Bool = core.boolAnd(%from.0, %under.0)
          %ref.0 : core.Cell = core.refCell(%index.0)
          %now.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.5, %ref.0)
          %was.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.4, %ref.0)
          %same.0 : base.Bool = core.same[base.Int](%now.0, %was.0)
          %later.0 : base.Bool = core.boolNot(%allocated.0)
          %kept.0 : base.Bool = core.boolOr(%later.0, %same.0)
          ret(%kept.0)
      }
      %Cell_value.kept.0 : base.Unit = core.assumeSpecification(%forallInt.0)
      %List_elems.1 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %forallInt.1 : base.Bool = core.forallInt {
        every.1(%index.1 : base.Int):
          %from.1 : base.Bool = core.le(0, %index.1)
          %under.1 : base.Bool = core.lt(%index.1, %next.2)
          %allocated.1 : base.Bool = core.boolAnd(%from.1, %under.1)
          %ref.1 : core.List = core.refList(%index.1)
          %now.1 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%List_elems.1, %ref.1)
          %was.1 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%List_elems.0, %ref.1)
          %same.1 : base.Bool = core.same[base.Sequence(base.Int)](%now.1, %was.1)
          %later.1 : base.Bool = core.boolNot(%allocated.1)
          %kept.1 : base.Bool = core.boolOr(%later.1, %same.1)
          ret(%kept.1)
      }
      %List_elems.kept.0 : base.Unit = core.assumeSpecification(%forallInt.1)
      %List_marks.1 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %forallInt.2 : base.Bool = core.forallInt {
        every.2(%index.2 : base.Int):
          %from.2 : base.Bool = core.le(0, %index.2)
          %under.2 : base.Bool = core.lt(%index.2, %next.2)
          %allocated.2 : base.Bool = core.boolAnd(%from.2, %under.2)
          %ref.2 : core.List = core.refList(%index.2)
          %now.2 : core.Map(base.String, base.Bool) = core.mapSelect[core.List, core.Map(base.String, base.Bool)](%List_marks.1, %ref.2)
          %was.2 : core.Map(base.String, base.Bool) = core.mapSelect[core.List, core.Map(base.String, base.Bool)](%List_marks.0, %ref.2)
          %same.2 : base.Bool = core.same[core.Map(base.String, base.Bool)](%now.2, %was.2)
          %later.2 : base.Bool = core.boolNot(%allocated.2)
          %kept.2 : base.Bool = core.boolOr(%later.2, %same.2)
          ret(%kept.2)
      }
      %List_marks.kept.0 : base.Unit = core.assumeSpecification(%forallInt.2)
      %count.1 : base.Int = core.varGet_count
      %kept.3 : base.Bool = core.same[base.Int](%count.1, %count.0)
      %count.kept.0 : base.Unit = core.assumeSpecification(%kept.3)
      %Cell_value.6 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.6, %d.0)
      ret(%v.0)
  }
}

facts: []
core round trip: same text
main(3): dyn returned 3, core returned 3
-/
#guard_msgs in
#eval threads (checked allocates) (threadedRuns := false) (runs := [("main", #[.int 3])])

-- Unlike the allocation above, changing a cell that existed at entry breaks the exit check.
/--
info: facts: []
core round trip: same text
main(3): dyn returned 5, core failed fault DIFFER
main(3) stops at .toy.keep!fault.Cell_value.frame#0
-/
#guard_msgs in
#eval threadsOver CoreToy.env (checked "      %u.1 : base.Unit = core.heapSet_Cell_value(%c.0, 5)\n      ret(7)\n")
  (shown := fun _ => false) (after := fun m _ c => do
    runBoth m c "main" #[.int 3]
    match Convert.Exec.run c (nm ["toy", "main"]) [(Input.int 3).core] with
    | .ok (.assertionFailed label) => IO.println s!"main(3) stops at {label}"
    | _ => throw (.userError "expected an assertion failure"))

/-- The lines of a threaded module that state or check something. -/
private def checking (l : String) : Bool :=
  stating l || (l.splitOn "core.assertFault").length > 1 || l.contains "writes" ||
    (l.endsWith "):" && !l.contains "%")

/-- `scan`, with an empty frame, leaves by a loop's exit and by an error's; `mk`, without a frame,
makes a cell, and `main` calls it; `alone` makes one too, and nothing calls it. -/
private def exitsLowered := "module toy {
  func @toy.scan(%c.0 : core.Cell) -> base.Except(base.Int, base.Int)
    writes() {
    entry.0(%c.0 : core.Cell):
      jump ^head.0()
    head.0():
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      %p.0 : base.Bool = core.gt(%v.0, 0)
      branch(%p.0) ^body.0() ^fail.0()
    body.0():
      %q.0 : base.Bool = core.gt(%v.0, 9)
      branch(%q.0) ^out.0() ^head.0()
    out.0():
      %o.0 : base.Except(base.Int, base.Int) = base.ok[base.Int, base.Int](%v.0)
      ret(%o.0)
    fail.0():
      %e.0 : base.Except(base.Int, base.Int) = base.error[base.Int, base.Int](%v.0)
      ret(%e.0)
  }
  func @toy.mk() -> core.Cell {
    entry.0():
      %n.0 : core.Cell = core.heapNew_Cell
      ret(%n.0)
  }
  func @toy.alone() -> core.Cell {
    entry.0():
      %n.0 : core.Cell = core.heapNew_Cell
      ret(%n.0)
  }
  func @toy.main() -> base.Int {
    entry.0():
      %m.0 : core.Cell = base.callCode[[], core.Cell](@toy.mk)
      ret(0)
  }
}"

-- What the lowering ends each exit with (`framedOf`, as `lower` does): each of `scan`'s exits
-- checks its frame, `core.kept`, last before the jump; `mk`'s exit the frozen fields,
-- `core.keptFrozen`, since `main` calls it; `alone` and `main`, which nothing calls, nothing.
/--
info:   func @toy.scan(%c.0 : core.Cell) -> base.Except(base.Int, base.Int)
      %frame.0 : base.Unit = core.kept
      ret(%o.0)
      %frame.1 : base.Unit = core.kept
      ret(%e.0)
  func @toy.mk() -> core.Cell {
      %frame.0 : base.Unit = core.keptFrozen
      ret(%n.0)
  func @toy.alone() -> core.Cell {
      ret(%n.0)
  func @toy.main() -> base.Int {
      ret(0)
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read exitsLowered | throw (.userError "does not read")
  let .ok m := framedOf m | throw (.userError "not framed")
  for line in (toString m).splitOn "\n" do
    if line.startsWith "  func" || line.contains "core.kept" || line.contains "ret(" then
      IO.println line

/-- `f`, with an empty frame if `checked`, ends its exit with the check of `op`, as the lowering
leaves a body whose exits check what it keeps. -/
private def keptBody (checked : Bool) (op : String) := s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int{if checked then "\n    writes()" else ""} \{
    entry.0(%x.0 : base.Int):
      %frame.0 : base.Unit = core.{op}
      ret(%x.0)
  }
}"

-- The conversion to Core has no form of a check of what a body keeps, which only threading writes
-- out: converted as the lowering leaves it, it is refused; threaded, `core.kept` of a body with an
-- empty frame and `core.keptFrozen` of one without, it converts.
/--
info: kept: (some (.core.kept has no Core form))
keptFrozen: (some (.core.keptFrozen has no Core form))
-/
#guard_msgs in
#eval show IO Unit from do
  for (checked, op) in [(true, "kept"), (false, "keptFrozen")] do
    IO.println s!"{op}: {(← refusal (keptBody false op)).map toString}"
    -- Threaded as the lowering leaves it, its check already there.
    let .ok m ← read (keptBody checked op) | throw (.userError "does not read")
    let threaded := do
      let demoted ← ((Lower.Stage.of (← sourced m)).cases >>= (·.demote)).mapError toString
      (demoted.thread).mapError toString
    let t ← IO.ofExcept threaded
    discard <| IO.ofExcept (ToyCore.audited (t.toCore (onlyUsedTypes := true)))

-- An exit in a loop and an error exit: each asserts the frame.
/--
info:     head.0():
    body.0():
    out.0():
      %Cell_value.frame.0 : base.Unit = core.assertFault(%forallInt.0)
      %List_elems.frame.0 : base.Unit = core.assertFault(%forallInt.1)
      %List_marks.frame.0 : base.Unit = core.assertFault(%forallInt.2)
      %count.frame.0 : base.Unit = core.assertFault(%kept.3)
      %next.frame.0 : base.Unit = core.assertFault(%grown.0)
    fail.0():
      %Cell_value.frame.1 : base.Unit = core.assertFault(%forallInt.3)
      %List_elems.frame.1 : base.Unit = core.assertFault(%forallInt.4)
      %List_marks.frame.1 : base.Unit = core.assertFault(%forallInt.5)
      %count.frame.1 : base.Unit = core.assertFault(%kept.7)
      %next.frame.1 : base.Unit = core.assertFault(%grown.1)
      %next.call.0 : base.Unit = core.assumeLowering(%grown.0)
      %Cell_value.kept.0 : base.Unit = core.assumeSpecification(%forallInt.0)
      %List_elems.kept.0 : base.Unit = core.assumeSpecification(%forallInt.1)
      %List_marks.kept.0 : base.Unit = core.assumeSpecification(%forallInt.2)
      %count.kept.0 : base.Unit = core.assumeSpecification(%kept.3)
facts: []
core round trip: same text
-/
#guard_msgs in
#eval threads (checked (ret := "base.Except(base.Int, base.Int)") "      jump ^head.0()
    head.0():
      %v.1 : base.Int = core.heapGet_Cell_value(%c.0)
      %p.0 : base.Bool = core.gt(%v.1, 0)
      branch(%p.0) ^body.0() ^fail.0()
    body.0():
      %q.0 : base.Bool = core.gt(%v.1, 9)
      branch(%q.0) ^out.0() ^head.0()
    out.0():
      %o.0 : base.Except(base.Int, base.Int) = base.ok[base.Int, base.Int](%v.1)
      ret(%o.0)
    fail.0():
      %e.0 : base.Except(base.Int, base.Int) = base.error[base.Int, base.Int](%v.1)
      ret(%e.0)
") (shown := checking)

-- Recursive, and calling a second function with an empty frame: the frame is stated after each
-- call, the recursive one too, and the conversion refuses the cycle of calls
-- (`Convert.recursion?`).  The acyclic controls that convert: `checked allocates` above, a
-- caller's statement of the frame, and `frozenGlobal false` below, a framed body calling another.
/--
info:       %Cell_value.frame.0 : base.Unit = core.assertFault(%forallInt.0)
      %List_elems.frame.0 : base.Unit = core.assertFault(%forallInt.1)
      %List_marks.frame.0 : base.Unit = core.assertFault(%forallInt.2)
      %count.frame.0 : base.Unit = core.assertFault(%kept.3)
      %next.frame.0 : base.Unit = core.assertFault(%grown.0)
    more.0():
      %next.call.0 : base.Unit = core.assumeLowering(%grown.0)
      %Cell_value.kept.0 : base.Unit = core.assumeSpecification(%forallInt.0)
      %List_elems.kept.0 : base.Unit = core.assumeSpecification(%forallInt.1)
      %List_marks.kept.0 : base.Unit = core.assumeSpecification(%forallInt.2)
      %count.kept.0 : base.Unit = core.assumeSpecification(%kept.3)
      %Cell_value.frame.0 : base.Unit = core.assertFault(%forallInt.6)
      %List_elems.frame.0 : base.Unit = core.assertFault(%forallInt.7)
      %List_marks.frame.0 : base.Unit = core.assertFault(%forallInt.8)
      %count.frame.0 : base.Unit = core.assertFault(%kept.11)
      %next.frame.0 : base.Unit = core.assertFault(%grown.2)
    done.0():
      %next.call.1 : base.Unit = core.assumeLowering(%grown.1)
      %Cell_value.kept.1 : base.Unit = core.assumeSpecification(%forallInt.3)
      %List_elems.kept.1 : base.Unit = core.assumeSpecification(%forallInt.4)
      %List_marks.kept.1 : base.Unit = core.assumeSpecification(%forallInt.5)
      %count.kept.1 : base.Unit = core.assumeSpecification(%kept.7)
      %Cell_value.frame.1 : base.Unit = core.assertFault(%forallInt.9)
      %List_elems.frame.1 : base.Unit = core.assertFault(%forallInt.10)
      %List_marks.frame.1 : base.Unit = core.assertFault(%forallInt.11)
      %count.frame.1 : base.Unit = core.assertFault(%kept.15)
      %next.frame.1 : base.Unit = core.assertFault(%grown.3)
facts: []
core: .toy.down: the calls @.toy.down → @.toy.down form a cycle, and the stage does not declare that the module's functions count the depth of their calls
-/
#guard_msgs in
#eval threads "module toy {
  func @toy.inner(%c.0 : core.Cell) -> base.Int
    writes() {
    entry.0(%c.0 : core.Cell):
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.0)
  }
  func @toy.down(%c.0 : core.Cell, %n.0 : base.Int) -> base.Int
    writes() {
    entry.0(%c.0 : core.Cell, %n.0 : base.Int):
      %p.0 : base.Bool = core.gt(%n.0, 0)
      branch(%p.0) ^more.0() ^done.0()
    more.0():
      %m.0 : base.Int = core.sub(%n.0, 1)
      %r.0 : base.Int = base.callCode[[core.Cell, base.Int], base.Int](@toy.down, %c.0, %m.0)
      ret(%r.0)
    done.0():
      %v.0 : base.Int = base.callCode[[core.Cell], base.Int](@toy.inner, %c.0)
      ret(%v.0)
  }
}" (shown := checking)

-- Under a frozen field, which a body's allocation writes, the frame keeps it too: `keep` checks
-- it at its exit and `main` states it after the call; `main`, which makes a cell but which nothing
-- calls, checks nothing at its own exit.
/--
info:       %Cell_value.frame.0 : base.Unit = core.assertFault(%forallInt.0)
      %List_elems.frame.0 : base.Unit = core.assertFault(%forallInt.1)
      %List_marks.frame.0 : base.Unit = core.assertFault(%forallInt.2)
      %count.frame.0 : base.Unit = core.assertFault(%kept.3)
      %next.frame.0 : base.Unit = core.assertFault(%grown.0)
      %next.call.0 : base.Unit = core.assumeLowering(%grown.0)
      %Cell_value.kept.0 : base.Unit = core.assumeSpecification(%forallInt.0)
      %List_elems.kept.0 : base.Unit = core.assumeSpecification(%forallInt.1)
      %List_marks.kept.0 : base.Unit = core.assumeSpecification(%forallInt.2)
      %count.kept.0 : base.Unit = core.assumeSpecification(%kept.3)
facts: []
core round trip: same text
-/
#guard_msgs in
#eval threadsOver CoreFrozenCell.env (checked allocates) (shown := checking)

-- A global the body writes: its exit's check of it.
/--
info:       %Cell_value.frame.0 : base.Unit = core.assertFault(%forallInt.0)
      %List_elems.frame.0 : base.Unit = core.assertFault(%forallInt.1)
      %List_marks.frame.0 : base.Unit = core.assertFault(%forallInt.2)
      %count.frame.0 : base.Unit = core.assertFault(%kept.3)
      %next.frame.0 : base.Unit = core.assertFault(%grown.0)
      %next.call.0 : base.Unit = core.assumeLowering(%grown.0)
      %Cell_value.kept.0 : base.Unit = core.assumeSpecification(%forallInt.0)
      %List_elems.kept.0 : base.Unit = core.assumeSpecification(%forallInt.1)
      %List_marks.kept.0 : base.Unit = core.assumeSpecification(%forallInt.2)
      %count.kept.0 : base.Unit = core.assumeSpecification(%kept.3)
facts: []
core round trip: same text
-/
#guard_msgs in
#eval threads (checked "      %u.1 : base.Unit = core.varSet_count(7)\n      ret(7)\n") (shown := checking)

/-- `mk`, without a frame, makes a cell, directly or by calling `g` if `relay`. The allocator
returns by a jump or, if `arms`, from both arms of a branch. `main` writes its cell's field
before the call and reads it after. -/
private def unframed (arms : Bool) (relay := false) :=
  let allocator := if relay then "g" else "mk"
  let caller := if !relay then "" else "  func @toy.mk(%b.0 : base.Bool) -> base.Int {
    entry.0(%b.0 : base.Bool):
      %r.0 : base.Int = base.callCode[[base.Bool], base.Int](@toy.g, %b.0)
      ret(%r.0)
  }\n"
  s!"module toy \{
  func @toy.{allocator}(%b.0 : base.Bool) -> base.Int \{
    entry.0(%b.0 : base.Bool):
      %n.0 : core.Cell = core.heapNew_Cell
{if arms then "      branch(%b.0) ^_(1) ^_(0)" else "      ret(1)"}
  }
{caller}  func @toy.main(%b.0 : base.Bool) -> base.Int \{
    entry.0(%b.0 : base.Bool):
      %c.0 : core.Cell = core.heapNew_Cell
      %u.0 : base.Unit = core.heapSet_Cell_value(%c.0, 5)
      %r.0 : base.Int = base.callCode[[base.Bool], base.Int](@toy.mk, %b.0)
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.0)
  }
}"

-- A body without a frame that may raise the counter keeps the frozen fields: under a frozen
-- field, `mk`, which `main` calls, checks it at its exit and `main` states it after the call, by
-- the lowering's rule, and checks nothing at its own exit, since nothing calls it; without one,
-- only the counter is stated.
/--
info: under a frozen field
      %Cell_value.frame.0 : base.Unit = core.assertFault(%forallInt.0)
      %next.frame.0 : base.Unit = core.assertFault(%grown.0)
      %next.call.0 : base.Unit = core.assumeLowering(%grown.0)
      %Cell_value.keptFrozen.0 : base.Unit = core.assumeLowering(%forallInt.0)
facts: []
core round trip: same text
without one
      %next.frame.0 : base.Unit = core.assertFault(%grown.0)
      %next.call.0 : base.Unit = core.assumeLowering(%grown.0)
facts: []
core round trip: same text
-/
#guard_msgs in
#eval show IO Unit from do
  IO.println "under a frozen field"
  threadsOver CoreFrozenCell.env (unframed false) (shown := checking)
  IO.println "without one"
  threads (unframed false) (shown := checking)

-- A raw demoted module can return from a branch's arm without a frame check. Its caller
-- cannot assume that frame. Framing the same module checks both arms, and framing the jump
-- twin checks its single exit; either caller can then rely on the frame.
/--
info: arms true, framed false
      %next.call.0 : base.Unit = core.assumeLowering(%grown.0)
arms true, framed true
    exit.0():
      %Cell_value.frame.0 : base.Unit = core.assertFault(%forallInt.0)
      %next.frame.0 : base.Unit = core.assertFault(%grown.0)
    exit.1():
      %Cell_value.frame.1 : base.Unit = core.assertFault(%forallInt.1)
      %next.frame.1 : base.Unit = core.assertFault(%grown.1)
      %next.call.0 : base.Unit = core.assumeLowering(%grown.0)
      %Cell_value.keptFrozen.0 : base.Unit = core.assumeLowering(%forallInt.0)
arms false, framed true
      %Cell_value.frame.0 : base.Unit = core.assertFault(%forallInt.0)
      %next.frame.0 : base.Unit = core.assertFault(%grown.0)
      %next.call.0 : base.Unit = core.assumeLowering(%grown.0)
      %Cell_value.keptFrozen.0 : base.Unit = core.assumeLowering(%forallInt.0)
-/
#guard_msgs in
#eval show IO Unit from do
  for (arms, framed) in [(true, false), (true, true), (false, true)] do
    IO.println s!"arms {arms}, framed {framed}"
    let .ok m ← Module.read CoreFrozenCell.env (unframed arms) "toy.dyn"
      | throw (.userError "does not read")
    let .ok m := sourced m >>= (if framed then framedOf else pure) | throw (.userError "not well formed")
    if h : DemotedUnder Core.keepsRegions m.raw then
      match (Lower.Stage.first m h).unforged >>= (·.thread) with
      | .error e => IO.println e
      | .ok t =>
        for line in (toString t.stage.module).splitOn "\n" do
          if checking line then IO.println line
    else throw (.userError "not demoted")

/-! ## What a loop keeps

The loop writes the field of `c`, a cell allocated before it, and calls `grow`, whose body writes
the list's sequence: the head keeps every other cell's field and nothing of the sequences. -/

private def looping := "module toy {
  func @toy.grow(%l.0 : core.List) -> base.Unit {
    entry.0(%l.0 : core.List):
      %s.0 : base.Sequence(base.Int) = core.heapGet_List_elems(%l.0)
      %s.1 : base.Sequence(base.Int) = core.seqBuild[base.Int](%s.0, 1)
      %u.0 : base.Unit = core.heapSet_List_elems(%l.0, %s.1)
      ret(%u.0)
  }
  func @toy.main(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      %c.0 : core.Cell = core.heapNew_Cell
      %d.0 : core.Cell = core.heapNew_Cell
      %l.0 : core.List = core.heapNew_List
      %u.0 : base.Unit = core.heapSet_Cell_value(%d.0, 7)
      jump ^head.0(%n.0)
    head.0(%i.0 : base.Int):
      %more.0 : base.Bool = core.gt(%i.0, 0)
      branch(%more.0) ^body.0() ^done.0()
    body.0():
      %u.1 : base.Unit = core.heapSet_Cell_value(%c.0, %i.0)
      %u.2 : base.Unit = base.callCode[[core.List], base.Unit](@toy.grow, %l.0)
      %j.0 : base.Int = core.sub(%i.0, 1)
      jump ^head.0(%j.0)
    done.0():
      %v.0 : base.Int = core.heapGet_Cell_value(%d.0)
      ret(%v.0)
  }
}"

/--
info: module toy {
  func @toy.grow(%l.0 : core.List) -> base.Unit {
    entry.0(%l.0 : core.List):
      %List_elems.0 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %s.0 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%List_elems.0, %l.0)
      %s.1 : base.Sequence(base.Int) = core.seqBuild[base.Int](%s.0, 1)
      %List_elems.1 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %List_elems.2 : core.Map(core.List, base.Sequence(base.Int)) = core.mapUpdate[core.List, base.Sequence(base.Int)](%List_elems.1, %l.0, %s.1)
      %u.0 : base.Unit = core.varSet_List_elems(%List_elems.2)
      ret(%u.0)
  }
  func @toy.main(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      %i.cell.0 : base.Ref(base.Int) = base.refNew[base.Int](0)
      %next.0 : base.Int = core.varGet_next
      %c.0 : core.Cell = core.refCell(%next.0)
      %next.1 : base.Int = core.add(%next.0, 1)
      %u.3 : base.Unit = core.varSet_next(%next.1)
      %Cell_value.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.1 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.0, %c.0, 0)
      %u.4 : base.Unit = core.varSet_Cell_value(%Cell_value.1)
      %next.2 : base.Int = core.varGet_next
      %d.0 : core.Cell = core.refCell(%next.2)
      %next.3 : base.Int = core.add(%next.2, 1)
      %u.5 : base.Unit = core.varSet_next(%next.3)
      %Cell_value.2 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.3 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.2, %d.0, 0)
      %u.6 : base.Unit = core.varSet_Cell_value(%Cell_value.3)
      %next.4 : base.Int = core.varGet_next
      %l.0 : core.List = core.refList(%next.4)
      %next.5 : base.Int = core.add(%next.4, 1)
      %u.7 : base.Unit = core.varSet_next(%next.5)
      %List_elems.0 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %init.2 : base.Sequence(base.Int) = core.seqEmpty[base.Int]
      %List_elems.1 : core.Map(core.List, base.Sequence(base.Int)) = core.mapUpdate[core.List, base.Sequence(base.Int)](%List_elems.0, %l.0, %init.2)
      %u.8 : base.Unit = core.varSet_List_elems(%List_elems.1)
      %List_marks.0 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %init.4 : core.Map(base.String, base.Bool) = core.mapConst_String[base.Bool](false)
      %List_marks.1 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.mapUpdate[core.List, core.Map(base.String, base.Bool)](%List_marks.0, %l.0, %init.4)
      %u.9 : base.Unit = core.varSet_List_marks(%List_marks.1)
      %Cell_value.4 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.5 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.4, %d.0, 7)
      %u.0 : base.Unit = core.varSet_Cell_value(%Cell_value.5)
      %set.0 : base.Unit = base.refSet[base.Int](%i.cell.0, %n.0)
      %entry_next.0 : base.Int = core.varGet_next
      %entry_Cell_value.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      jump ^head.0()
    head.0():
      %loop_counter.0 : base.Unit = base.loopInvariant {
        inv.0():
          %next.6 : base.Int = core.varGet_next
          %grown.0 : base.Bool = core.le(%entry_next.0, %next.6)
          ret(%grown.0)
      }
      %Cell_value.loop_kept.0 : base.Unit = base.loopInvariant {
        inv.1():
          %Cell_value.9 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
          %forallInt.0 : base.Bool = core.forallInt {
            every.0(%index.0 : base.Int):
              %from.0 : base.Bool = core.le(0, %index.0)
              %under.0 : base.Bool = core.lt(%index.0, %entry_next.0)
              %allocated.0 : base.Bool = core.boolAnd(%from.0, %under.0)
              %ref.0 : core.Cell = core.refCell(%index.0)
              %now.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.9, %ref.0)
              %was.0 : base.Int = core.mapSelect[core.Cell, base.Int](%entry_Cell_value.0, %ref.0)
              %same.0 : base.Bool = core.same[base.Int](%now.0, %was.0)
              %later.0 : base.Bool = core.boolNot(%allocated.0)
              %kept.0 : base.Bool = core.boolOr(%later.0, %same.0)
              %named.0 : base.Bool = core.same[core.Cell](%ref.0, %c.0)
              %excepted.0 : base.Bool = core.boolOr(%named.0, %kept.0)
              ret(%excepted.0)
          }
          ret(%forallInt.0)
      }
      %i.0 : base.Int = base.refGet[base.Int](%i.cell.0)
      %more.0 : base.Bool = core.gt(%i.0, 0)
      branch(%more.0) ^body.0() ^done.0()
    body.0():
      %Cell_value.6 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.7 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.6, %c.0, %i.0)
      %u.1 : base.Unit = core.varSet_Cell_value(%Cell_value.7)
      %u.2 : base.Unit = base.callCode[[core.List], base.Unit](@toy.grow, %l.0)
      %j.0 : base.Int = core.sub(%i.0, 1)
      %set.1 : base.Unit = base.refSet[base.Int](%i.cell.0, %j.0)
      jump ^head.0()
    done.0():
      %Cell_value.8 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %v.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.8, %d.0)
      ret(%v.0)
  }
}

facts: []
core round trip: same text
main(0): dyn returned 7, core returned 7
main(3): dyn returned 7, core returned 7
-/
#guard_msgs in
#eval threads looping (runs := [("main", #[.int 0]), ("main", #[.int 3])]) (threadedRuns := false)

/-- `main` writes its cell's field and loops making cells, by a call of `mk`, with an empty frame,
if `call`, or in place. -/
private def makesInLoop (call : Bool) := s!"module toy \{
  func @toy.mk() -> core.Cell
    writes() \{
    entry.0():
      %n.0 : core.Cell = core.heapNew_Cell
      ret(%n.0)
  }
  func @toy.main(%k.0 : base.Int) -> base.Int \{
    entry.0(%k.0 : base.Int):
      %c.0 : core.Cell = core.heapNew_Cell
      %u.0 : base.Unit = core.heapSet_Cell_value(%c.0, 5)
      jump ^head.0()
    head.0():
      %p.0 : base.Bool = core.gt(%k.0, 0)
      branch(%p.0) ^body.0() ^done.0()
    body.0():
{if call then "      %m.0 : core.Cell = base.callCode[[], core.Cell](@toy.mk)"
  else "      %m.0 : core.Cell = core.heapNew_Cell"}
      jump ^head.0()
    done.0():
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.0)
  }
}"

/-- The loop invariants of a threaded module. -/
private def invariantLines (l : String) : Bool := l.contains "base.loopInvariant"

-- Under a frozen field, the head keeps it whether the loop makes cells in place or by a call of
-- a function with an empty frame, which keeps every field and every global: the call's twin
-- keeps them all at the head, the global too.
/--
info: in place
      %loop_counter.0 : base.Unit = base.loopInvariant {
      %Cell_value.loop_kept.0 : base.Unit = base.loopInvariant {
facts: []
core round trip: same text
by a call
      %loop_counter.0 : base.Unit = base.loopInvariant {
      %Cell_value.loop_kept.0 : base.Unit = base.loopInvariant {
      %List_elems.loop_kept.0 : base.Unit = base.loopInvariant {
      %List_marks.loop_kept.0 : base.Unit = base.loopInvariant {
      %count.loop_kept.0 : base.Unit = base.loopInvariant {
facts: []
core round trip: same text
-/
#guard_msgs in
#eval show IO Unit from do
  for call in [false, true] do
    IO.println (if call then "by a call" else "in place")
    threadsOver CoreFrozenCell.env (makesInLoop call) (shown := invariantLines)

/-- `f`, with an empty frame, writes the global and restores it; `main` loops calling it, or, if
`direct`, writes the global itself in the loop. -/
private def globalLoop (direct : Bool) := s!"module toy \{
  func @toy.f() -> base.Int
    writes() \{
    entry.0():
      %was.0 : base.Int = core.varGet_count
      %u.0 : base.Unit = core.varSet_count(7)
      %u.1 : base.Unit = core.varSet_count(%was.0)
      ret(%was.0)
  }
  func @toy.main(%k.0 : base.Int) -> base.Int \{
    entry.0(%k.0 : base.Int):
      jump ^head.0()
    head.0():
      %p.0 : base.Bool = core.gt(%k.0, 0)
      branch(%p.0) ^body.0() ^done.0()
    body.0():
      %m.0 : base.Int = base.callCode[[], base.Int](@toy.f)
{if direct then "      %u.0 : base.Unit = core.varSet_count(%k.0)\n" else ""}      jump ^head.0()
    done.0():
      ret(%k.0)
  }
}"

-- A global the loop writes only by calls that keep it is kept at the head; one it writes itself
-- is not.
/--
info: by calls
      %loop_counter.0 : base.Unit = base.loopInvariant {
      %Cell_value.loop_kept.0 : base.Unit = base.loopInvariant {
      %List_elems.loop_kept.0 : base.Unit = base.loopInvariant {
      %List_marks.loop_kept.0 : base.Unit = base.loopInvariant {
      %count.loop_kept.0 : base.Unit = base.loopInvariant {
facts: []
core round trip: same text
itself
      %loop_counter.0 : base.Unit = base.loopInvariant {
      %Cell_value.loop_kept.0 : base.Unit = base.loopInvariant {
      %List_elems.loop_kept.0 : base.Unit = base.loopInvariant {
      %List_marks.loop_kept.0 : base.Unit = base.loopInvariant {
facts: []
core round trip: same text
-/
#guard_msgs in
#eval show IO Unit from do
  for direct in [false, true] do
    IO.println (if direct then "itself" else "by calls")
    threads (globalLoop direct) (shown := invariantLines)

public section

/-- The toy policy without objects, so without an allocation counter, but with its global. -/
def countOnly : Core.Policy := { toyPolicy with objects := #[] }

-- The toy target under it, over which the test below threads a global kept in a loop.
#dyn_core_env CoreCountOnly for LowerTest.Toy (policy := countOnly)

end

-- Without objects there is no counter and no field to keep: the global still is.
/--
info:       %count.loop_kept.0 : base.Unit = base.loopInvariant {
facts: []
core round trip: same text
-/
#guard_msgs in
#eval threadsOver CoreCountOnly.env (globalLoop false) (shown := invariantLines)

/-! ## The havoc of the state, an entry, the facts' functions

`havoc` is what an operation of which nothing is known leaves; `main`, an entry, assumes that
the counter is not negative and that its cell is allocated, and asks whether a cell it made is,
by the fact's function, which threading names apart from the module's own
`core.allocated_Cell`. -/

private def facts := "module toy {
  func @toy.havoc() -> base.Unit {
    entry.0():
      %u.0 : base.Unit = core.havocState
      ret(%u.0)
  }
  func @core.allocated_Cell(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
  func @toy.main(%c.0 : core.Cell) -> base.Bool {
    entry.0(%c.0 : core.Cell):
      %d.0 : core.Cell = core.heapNew_Cell
      %a.0 : base.Bool = core.allocated[core.Cell](%d.0)
      %u.0 : base.Unit = core.assumeFact(%a.0)
      ret(true)
  }
}"

/--
info: module toy {
  func @toy.havoc() -> base.Unit {
    entry.0():
      %next.0 : base.Int = core.varGet_next
      %next.1 : base.Int = core.chooseInt
      %u.0 : base.Unit = core.varSet_next(%next.1)
      %grown.0 : base.Bool = core.le(%next.0, %next.1)
      %next.havoc.0 : base.Unit = core.assumeLowering(%grown.0)
      %Cell_value.0 : core.Map(core.Cell, base.Int) = core.choose[core.Map(core.Cell, base.Int)]
      %u.1 : base.Unit = core.varSet_Cell_value(%Cell_value.0)
      %List_elems.0 : core.Map(core.List, base.Sequence(base.Int)) = core.choose[core.Map(core.List, base.Sequence(base.Int))]
      %u.2 : base.Unit = core.varSet_List_elems(%List_elems.0)
      %List_marks.0 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.choose[core.Map(core.List, core.Map(base.String, base.Bool))]
      %u.3 : base.Unit = core.varSet_List_marks(%List_marks.0)
      %count.0 : base.Int = core.chooseInt
      %u.4 : base.Unit = core.varSet_count(%count.0)
      ret(%u.0)
  }
  func @core.allocated_Cell(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
  func @toy.main(%c.0 : core.Cell) -> base.Bool {
    entry.0(%c.0 : core.Cell):
      %next.3 : base.Int = core.varGet_next
      %started.0 : base.Bool = core.le(0, %next.3)
      %next.start.0 : base.Unit = core.assumeLowering(%started.0)
      %allocated.0 : base.Bool = base.callCode[[core.Cell, base.Int], base.Bool](@core.allocated_Cell.0, %c.0, %next.3)
      %allocated.start.0 : base.Unit = core.assumeLowering(%allocated.0)
      %next.0 : base.Int = core.varGet_next
      %d.0 : core.Cell = core.refCell(%next.0)
      %next.1 : base.Int = core.add(%next.0, 1)
      %u.1 : base.Unit = core.varSet_next(%next.1)
      %Cell_value.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %Cell_value.1 : core.Map(core.Cell, base.Int) = core.mapUpdate[core.Cell, base.Int](%Cell_value.0, %d.0, 0)
      %u.2 : base.Unit = core.varSet_Cell_value(%Cell_value.1)
      %next.2 : base.Int = core.varGet_next
      %a.0 : base.Bool = base.callCode[[core.Cell, base.Int], base.Bool](@core.allocated_Cell.0, %d.0, %next.2)
      %u.0 : base.Unit = core.assumeFact(%a.0)
      ret(true)
  }
  func @core.allocated_Cell.0(%v.0 : core.Cell, %next.0 : base.Int) -> base.Bool {
    entry.0(%v.0 : core.Cell, %next.0 : base.Int):
      %addr.0 : base.Int = core.getRefCell_addr(%v.0)
      %lo.0 : base.Bool = core.le(0, %addr.0)
      %hi.0 : base.Bool = core.lt(%addr.0, %next.0)
      %allocated.0 : base.Bool = core.boolAnd(%lo.0, %hi.0)
      ret(%allocated.0)
  }
}

facts: [.core.allocated_Cell#0]
core round trip: same text
-/
#guard_msgs in
#eval threads facts (entries := ["main"])

/-! ## Refusals

Each refused for exactly its reason, compared structurally, beside an accepted twin that differs in
the one feature. -/

/-- A function that writes or reads `op` of the state itself. -/
private def own (op : String) := s!"module toy \{
  func @toy.f() -> base.Int \{
    entry.0():
{op}      ret(0)
  }
}"

/-- info: .toy.f:.entry#0:1: .core.varSet_next writes the allocation counter or reads or writes a field's map, which only threading does -/
#guard_msgs in
#eval threadTwins (own "      %n.0 : base.Int = core.varGet_next\n      %u.0 : base.Unit = core.varSet_next(%n.0)\n")
  (own "      %n.0 : base.Int = core.varGet_next\n") (.heapVarOp (nm ["core", "varSet_next"]))

/-- info: .toy.f:.entry#0:0: .core.varGet_Cell_value writes the allocation counter or reads or writes a field's map, which only threading does -/
#guard_msgs in
#eval threadTwins (own "      %m.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value\n")
  (own "") (.heapVarOp (nm ["core", "varGet_Cell_value"]))

/-- A cell read: made from the address `x`, or allocated. -/
private def dangling (forged : Bool) := s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      %c.0 : core.Cell = {if forged then "core.refCell(%x.0)" else "core.heapNew_Cell"}
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.0)
  }
}"

/-- info: .toy.f:.entry#0:0: .core.refCell makes a reference from an address, which names no object the heap is known to have -/
#guard_msgs in
#eval threadTwins (dangling true) (dangling false) (.forgedReference (nm ["core", "refCell"]))

/-! ## A reference carried by a block parameter

Demotion gives the cell of a block parameter of a reference type the type's placeholder, its
constructor at address `0`, which no run reads (`Core.placeholders`); forging is decided before
demotion adds it (`Stage.demote`, `Padded`), so the placeholder threads, converts and runs, through
a join, through a loop, and, in the chain, as the result of a fragment of more than one block.
For a separately demoted module, `Stage.unforged` cannot tell a placeholder from a forged
reference and refuses either. -/

/-- `f x` makes a cell on either arm of a branch on the sign of `x`, holding `x` or `7`, and
reads it after the join. -/
private def joined := "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %neg.0 : base.Bool = core.lt(%x.0, 0)
      branch(%neg.0) ^a.0() ^b.0()
    a.0():
      %c.0 : core.Cell = core.heapNew_Cell
      %u.0 : base.Unit = core.heapSet_Cell_value(%c.0, %x.0)
      jump ^join.0(%c.0)
    b.0():
      %c.1 : core.Cell = core.heapNew_Cell
      %u.1 : base.Unit = core.heapSet_Cell_value(%c.1, 7)
      jump ^join.0(%c.1)
    join.0(%p.0 : core.Cell):
      %v.0 : base.Int = core.heapGet_Cell_value(%p.0)
      ret(%v.0)
  }
}"

/-- `f x` adds `2` to a cell `x` times, the cell carried round the loop. -/
private def looped := "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %c.0 : core.Cell = core.heapNew_Cell
      %z.0 : base.Int = const 0
      jump ^head.0(%c.0, %z.0)
    head.0(%p.0 : core.Cell, %i.0 : base.Int):
      %more.0 : base.Bool = core.lt(%i.0, %x.0)
      branch(%more.0) ^body.0() ^done.0()
    body.0():
      %v.0 : base.Int = core.heapGet_Cell_value(%p.0)
      %w.0 : base.Int = core.add(%v.0, 2)
      %u.0 : base.Unit = core.heapSet_Cell_value(%p.0, %w.0)
      %j.0 : base.Int = core.add(%i.0, 1)
      jump ^head.0(%p.0, %j.0)
    done.0():
      %r.0 : base.Int = core.heapGet_Cell_value(%p.0)
      ret(%r.0)
  }
}"

/--
info: joined:
      %default.0 : core.Cell = core.refCell(0)
      %p.cell.0 : base.Ref(core.Cell) = base.refNew[core.Cell](%default.0)
facts: []
core round trip: same text
f(int.neg(2)): dyn returned -2, core returned -2
f(int.neg(2)): dyn returned -2, core returned -2
f(3): dyn returned 7, core returned 7
f(3): dyn returned 7, core returned 7
looped:
      %default.0 : core.Cell = core.refCell(0)
      %p.cell.0 : base.Ref(core.Cell) = base.refNew[core.Cell](%default.0)
facts: []
core round trip: same text
f(0): dyn returned 0, core returned 0
f(0): dyn returned 0, core returned 0
f(3): dyn returned 6, core returned 6
f(3): dyn returned 6, core returned 6
-/
#guard_msgs in
#eval do
  -- The placeholder and the cell it goes into.
  let placeholder (line : String) : Bool :=
    line.contains "%default" || line.contains "base.Ref(core.Cell)"
  IO.println "joined:"
  threads joined (runs := [("f", #[.int (-2)]), ("f", #[.int 3])]) (shown := placeholder)
  IO.println "looped:"
  threads looped (runs := [("f", #[.int 0]), ("f", #[.int 3])]) (shown := placeholder)

/--
info: .toy.f:.entry#0:1: .core.refCell makes a reference from an address, which names no object the heap is known to have
unforged
-/
#guard_msgs in
#eval show IO Unit from do
  for text in [joined, dangling false] do
    let .ok m ← read text | throw (.userError "does not read")
    let .ok cased := (Lower.Stage.of m).cases | throw (.userError "no cases")
    match demoteUnder Core.keepsRegions Core.placeholders cased.module (demotable_cased cased.shape) with
    | .error _ => throw (.userError "not demoted")
    | .ok d =>
      match (cased.next d.val d.property).unforged with
      | .error e => IO.println e
      | .ok _ => IO.println "unforged"

/-- The table from a Core-shaped target to itself: each operation its own (`Fragment.sameOp`), and
what the target's policy asks of the lowered module (`Lower.Table.ofPolicy`'s `frames`). -/
private def sameOps (tgt : Env Unit) [base ≼ tgt] [Core.Vocab.env ≼ tgt] [Core.Target tgt] :
    Lower.Table tgt tgt :=
  { Lower.Table.ofPolicy tgt tgt with
    insn := fun _ i => match i with
      | .apply _ _ r typeArgs args _ _ => Fragment.sameOp r.name typeArgs.args args.size
      | .const .. => throw .constant
    term := fun t => match t with
      | .apply _ r typeArgs args _ _ => Fragment.sameOp r.name typeArgs.args args.size }

/-- The table from `CoreToy` to itself (`sameOps`), but `core.heapNew_Cell`, whose fragment
allocates in a block of its own, so that the block after the operation takes the new cell as its
parameter. -/
private def ownOps : Lower.Table CoreToy.env CoreToy.env :=
  let defaults := sameOps CoreToy.env
  let new := nm ["core", "heapNew_Cell"]
  { defaults with
    insn := fun lits i => match i with
      | .apply _ _ r .. =>
        if r.name == new then do
          let emit ← Fragment.emitter CoreToy.env new #[]
          Fragment.buildRaw #[] 1 fun _ exits => do
            let c ← emit (.str .base "c") #[]
            let made ← Build.Raw.freshLabel
            Build.Raw.jump (Build.Raw.goto made)
            Build.Raw.startBlock made
            Build.Raw.jump (Build.Raw.goto exits[0]! #[c])
        else defaults.insn lits i
      | .const .. => throw .constant }

/--
info: module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %default.0 : core.Cell = core.refCell(0)
      %c.cell.0 : base.Ref(core.Cell) = base.refNew[core.Cell](%default.0)
      %c.1 : core.Cell = core.heapNew_Cell
      jump ^lower.1()
    lower.1():
      %set.0 : base.Unit = base.refSet[core.Cell](%c.cell.0, %c.1)
      jump ^lower.0()
    lower.0():
      %c.0 : core.Cell = base.refGet[core.Cell](%c.cell.0)
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.0)
  }
}

f(4): dyn returned 0, core returned 0
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read (dangling false) | throw (.userError "does not read")
  match Lower.Pipeline.run ownOps m with
  | .error e => IO.println e
  | .ok stages =>
    IO.println stages.demoted.module
    match ToyCore.premised stages.threaded.toCore with
    | .error e => IO.println s!"core: {e}"
    | .ok c => runBoth m (c.mapOrigin (·.info)) "f" #[.int 4]

/-- A module with a ghost whose region reads a field, or without the ghost. -/
private def ghostly (ghost : Bool) : String := s!"module toy \{{if ghost then "
  ghost @toy.g : base.Int = {
    init.0():
      %c.0 : core.Cell = core.refCell(0)
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.0)
  }" else ""}
  func @toy.f(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}"

/-- info: .toy: ghosts are not threaded -/
#guard_msgs in
#eval threadTwins (ghostly true) (ghostly false) .ghosts

/-- An extern whose clause reads at the call the field of `cell`: the call's result, which the
state at the call does not name, or the parameter's. -/
private def readsAtCall (cell : String) := s!"module toy \{
  extern func @toy.make(%c.0 : core.Cell) -> core.Cell
    free ensures \{
      post.0(%r.0 : core.Cell):
        %cs.0 : base.Unit = core.callState
        %v.0 : base.Int = core.heapGet_Cell_value({cell})
        %w.0 : base.Int = core.atCall[base.Int](%v.0)
        %ok.0 : base.Bool = core.eq(%w.0, 0)
        ret(%ok.0)
    }
}"

/-- Fail unless the conversion of `refused`, threaded, refuses it for a reason `reason` holds of,
printing the refusal, and converts `twin`, threaded. -/
private def convertTwins (refused twin : String) (reason : Convert.Reason → Bool) : IO Unit := do
  let verdict (text : String) : IO (Except String (Except Convert.Error Unit)) := do
    match ← read text with
    | .error e => return .error e
    | .ok m => return (threadOf m).map fun t => t.toCore.map fun _ => ()
  match ← verdict refused with
  | .ok (.error e) =>
    unless reason e.reason do throw (.userError s!"refused for another reason: {e}")
    IO.println e
  | .ok (.ok ()) => throw (.userError "not refused")
  | .error e => throw (.userError e)
  match ← verdict twin with
  | .ok (.ok ()) => pure ()
  | .ok (.error e) => throw (.userError s!"the twin is refused: {e}")
  | .error e => throw (.userError e)

-- Threading writes the field read as a read of the field's map, and the conversion to Core,
-- whose rule it is, refuses the read at the call's result, and a clause that closes the state at
-- the call where it is not open; at the parameter it converts.
/--
info: .toy.make:.post#0:2: .core.mapSelect reads a map of the state at the call at %.r#0, which may name an object that state does not have
.toy.make:.post#0:2: ^.post#0 is reached in different states, at the call or after it, or closes the state at the call where it is not open
-/
#guard_msgs in
#eval do
  convertTwins (readsAtCall "%r.0") (readsAtCall "%c.0") (· matches .atCallReadsFresh _ _)
  convertTwins ((readsAtCall "%c.0").replace "        %cs.0 : base.Unit = core.callState\n" "")
    (readsAtCall "%c.0") (· matches .atCallUneven _)

/-- An extern whose clause assumes a cell is allocated, or that `1 = 1`. -/
private def allocatedIn (contract : Bool) := s!"module toy \{
  extern func @toy.f(%c.0 : core.Cell) -> base.Int
    requires \{
      pre.0():
        {if contract then "%a.0 : base.Bool = core.allocated[core.Cell](%c.0)" else "%a.0 : base.Bool = core.eq(1, 1)"}
        %u.0 : base.Unit = core.assumeLowering(%a.0)
        ret(true)
    }
}"

/-- info: .toy.f: core.allocated in a contract's region: a clause cannot call the function of it -/
#guard_msgs in
#eval threadTwins (allocatedIn true) (allocatedIn false) .allocatedInContract

/-- A body that asks whether a cell it made is allocated, and asserts or assumes the answer. -/
private def allocatedUse (stated : String) := s!"module toy \{
  func @toy.f() -> base.Int \{
    entry.0():
      %c.0 : core.Cell = core.heapNew_Cell
      %a.0 : base.Bool = core.allocated[core.Cell](%c.0)
      %u.0 : base.Unit = core.{stated}(%a.0)
      ret(0)
  }
}"

/-- info: .toy.f: core.allocated is used other than as what an assumption assumes -/
#guard_msgs in
#eval threadTwins (allocatedUse "assertProperty") (allocatedUse "assumeLowering") .allocatedNotAssumed

-- Dyn's engine does not run `core.allocated`, a contract's operation, which threading computes
-- from the counter: a module that applies it threads approximate, for verification only, as one
-- that states a havoc of the state does; its twin, which assumes a fact that holds instead,
-- threads exact.
/--
info: allocated: approximate true
twin: approximate false
-/
#guard_msgs in
#eval show IO Unit from do
  let twin :=
    (allocatedUse "assumeLowering").replace "core.allocated[core.Cell](%c.0)" "core.eq(1, 1)"
  for (name, text) in [("allocated", allocatedUse "assumeLowering"), ("twin", twin)] do
    match (← Module.read CoreToy.env text "toy.dyn").mapError toString >>= fun m => threadOf m with
    | .error e => IO.println s!"{name}: {e}"
    | .ok t => IO.println s!"{name}: approximate {t.stage.approximate}"

/-- A body whose logical binder's region havocs the state, if `havoc`, then assumes `false`. -/
private def binderHavoc (havoc : Bool) := s!"module toy \{
  func @toy.f() -> base.Bool \{
    entry.0():
      %q.0 : base.Bool = core.forallInt \{
        body.0(%i.0 : base.Int):{if havoc then "
          %u.0 : base.Unit = core.havocState" else ""}
          %b.0 : base.Unit = core.assumeLowering(false)
          ret(true)
      }
      ret(%q.0)
  }
}"

-- Without a counter, threading would make the havoc a unit constant and leave the region to its
-- assumption: refused where the havoc is, and its twin without it threads.
/-- info: .toy.f:.body#0:0: core.havocState in a region a binder, a loop invariant or a clause evaluates, on a target without an allocation counter, where threading keeps nothing of it -/
#guard_msgs in
#eval threadTwins (binderHavoc true) (binderHavoc false) .havocInRegion (tgt := CoreScalar.env)

-- With the counter, threading writes the havoc in the region as it does elsewhere, and the
-- conversion to Core refuses the region's choice.
/--
info:           %u.0 : base.Unit = core.varSet_next(%next.1)
facts: []
core: .toy.f:.body#0:2: .core.varSet_next is not an expression, so a contract cannot apply it
-/
#guard_msgs in
#eval threads (binderHavoc true) (shown := (·.contains "varSet_next("))

/-- A function with a body that writes its cell, with a `writes` frame or without. -/
private def bodyFrame (frame : Bool) := s!"module toy \{
  func @toy.put(%c.0 : core.Cell) -> base.Unit{if frame then "
    writes({
      frame.0():
        %loc.0 : base.Loc = core.objLoc[core.Cell](%c.0)
        ret(%loc.0)
    })" else ""} \{
    entry.0(%c.0 : core.Cell):
      %u.0 : base.Unit = core.heapSet_Cell_value(%c.0, 9)
      ret(%u.0)
  }
}"

/-- info: .toy.put: a function with a body has a writes frame that is not written empty, which nothing checks -/
#guard_msgs in
#eval threadTwins (bodyFrame true) (bodyFrame false) .uncheckedFrame

/-- `get`, which reads its cell, with a frame of one region that names no object, or with one
written empty. -/
private def noLocFrame (written : Bool) := s!"module toy \{
  func @toy.get(%c.0 : core.Cell) -> base.Int{if written then "\n    writes()" else "
    writes({
      frame.0():
        %loc.0 : base.Loc = core.noLoc
        ret(%loc.0)
    })"} \{
    entry.0(%c.0 : core.Cell):
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.0)
  }
}"

/-- `put` writes the frozen field of the cell it is given, or of a cell it makes. -/
private def frozenField (passed : Bool) := s!"module toy \{
  func @toy.put(%c.0 : core.Cell) -> base.Unit \{
    entry.0(%c.0 : core.Cell):{if passed then "" else "
      %c.1 : core.Cell = core.heapNew_Cell"}
      %u.0 : base.Unit = core.heapSet_Cell_value({if passed then "%c.0" else "%c.1"}, 9)
      ret(%u.0)
  }
}"

/-- `keep`, with an empty frame, reads its cell's field. -/
private def readsOnly := "module toy {
  func @toy.keep(%c.0 : core.Cell) -> base.Int
    writes() {
    entry.0(%c.0 : core.Cell):
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.0)
  }
}"

/-- `f`, without a frame, checks what a body with an empty frame keeps before it returns, or does
not. -/
private def misplaced (check : Bool) := s!"module toy \{
  func @toy.f() -> base.Int \{
    entry.0():{if check then "\n      %k.0 : base.Unit = core.kept" else ""}
      ret(0)
  }
}"

-- Only a frame written empty is one whose exits are checked: one region that names no object
-- is a frame nothing checks.  A write of a frozen field at the cell `put` is given changes what
-- exists, which nothing may; at a cell it makes it does not.  A module the chain did not make,
-- threaded without the check the lowering ends `keep`'s exit with, is refused; with it, it
-- threads.  A check where no frame asks it is refused.
/--
info: .toy.get: a function with a body has a writes frame that is not written empty, which nothing checks
.toy.put:.entry#0:1: .core.heapSet_Cell_value writes a frozen field of an object the function does not make, which nothing may change
.toy.keep: a function whose exits check what it keeps leaves by one that does not
.toy.f:.entry#0:0: .core.kept checks what a body keeps other than last before a jump to the exit of a body whose frame asks it
-/
#guard_msgs in
#eval do
  threadTwins (noLocFrame false) (noLocFrame true) .uncheckedFrame
  threadTwins (frozenField true) (frozenField false)
    (.frozenFieldWrite (nm ["core", "heapSet_Cell_value"])) (tgt := CoreFrozenCell.env)
  threadTwins readsOnly readsOnly .exitUnchecked (framedRefused := false)
  threadTwins (misplaced true) (misplaced false) (.misplacedFrameCheck (nm ["core", "kept"]))

/-- `outer`, with an empty frame, calls `inner`, with an empty frame or without one. -/
private def nestedFrame (framed : Bool) := s!"module toy \{
  func @toy.inner(%c.0 : core.Cell) -> base.Int{if framed then "\n    writes()" else ""} \{
    entry.0(%c.0 : core.Cell):
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.0)
  }
  func @toy.outer(%c.0 : core.Cell) -> base.Int
    writes() \{
    entry.0(%c.0 : core.Cell):
      %v.0 : base.Int = base.callCode[[core.Cell], base.Int](@toy.inner, %c.0)
      ret(%v.0)
  }
}"

/-- info: .toy.outer: a function with an empty writes frame calls .toy.inner, which has no empty frame -/
#guard_msgs in
#eval threadTwins (nestedFrame false) (nestedFrame true) (.frameCallee (nm ["toy", "inner"]))

/-- `outer`, with an empty frame, calls the extern `touch`, whose frame is one region returning
`loc`, which names its cell or nothing, or, without one, is written empty. -/
private def externFrameCalled (loc : Option String) := s!"module toy \{
  extern func @toy.touch(%c.0 : core.Cell) -> base.Int
{match loc with
  | some loc => s!"    writes(\{
      frame.0():
        %loc.0 : base.Loc = {loc}
        ret(%loc.0)
    })"
  | none => "    writes()"}
  func @toy.outer(%c.0 : core.Cell) -> base.Int
    writes() \{
    entry.0(%c.0 : core.Cell):
      %v.0 : base.Int = base.callCode[[core.Cell], base.Int](@toy.touch, %c.0)
      ret(%v.0)
  }
}"

/-- `keep`, with an empty frame, holds the code constant of `id`, which has no frame, and calls
it, or only holds it. -/
private def heldConstant (called : Bool) := s!"module toy \{
  func @toy.id(%x.0 : base.Int) -> base.Int \{
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
  func @toy.keep(%x.0 : base.Int) -> base.Int
    writes() \{
    entry.0(%x.0 : base.Int):
      %p.0 : base.Fn([base.Int], base.Int) = const @toy.id
{if called then "      %r.0 : base.Int = base.callCode[[base.Int], base.Int](%p.0, %x.0)\n      ret(%r.0)" else "      ret(%x.0)"}
  }
}"

/-- `keep`, with an empty frame, calls the code pointer it is given, or a code constant of a
function with an empty frame. -/
private def indirect (pointer : Bool) := s!"module toy \{
  func @toy.zero() -> base.Int
    writes() \{
    entry.0():
      ret(0)
  }
  func @toy.keep(%fp.0 : base.Fn([], base.Int)) -> base.Int
    writes() \{
    entry.0(%fp.0 : base.Fn([], base.Int)):
{if pointer then "" else "      %z.0 : base.Fn([], base.Int) = const @toy.zero\n"}      %r.0 : base.Int = base.callCode[[], base.Int]({if pointer then "%fp.0" else "%z.0"})
      ret(%r.0)
  }
}"

/-- The toy policy with its global frozen. -/
def frozenCount : Core.Policy :=
  { toyPolicy with globals := toyPolicy.globals.map ({ · with frozen := true }) }

#dyn_core_env CoreFrozenCount for LowerTest.Toy (policy := frozenCount)

/-- `keep`, with an empty frame, writes the frozen global or reads it; `outer`, with one too,
calls it. -/
private def frozenGlobal (write : Bool) := s!"module toy \{
  func @toy.keep() -> base.Int
    writes() \{
    entry.0():
{if write then "      %u.0 : base.Unit = core.varSet_count(7)\n      ret(7)" else "      %c.0 : base.Int = core.varGet_count\n      ret(%c.0)"}
  }
  func @toy.outer() -> base.Int
    writes() \{
    entry.0():
      %v.0 : base.Int = base.callCode[[], base.Int](@toy.keep)
      ret(%v.0)
  }
}"

-- A callee whose frame names an object, or is a region that names none, not written empty; a
-- call of a code pointer that is no code constant; a
-- held code constant of a function without a frame is no call, its call is; a write of a frozen
-- global, which no frame states, even past a call.
/--
info: .toy.outer: a function with an empty writes frame calls .toy.touch, which has no empty frame
.toy.outer: a function with an empty writes frame calls .toy.touch, which has no empty frame
.toy.keep: a function with an empty writes frame calls a code pointer it does not name
.toy.keep: a function with an empty writes frame calls .toy.id, which has no empty frame
.toy.keep:.entry#0:1: .core.varSet_count writes a frozen global, which nothing may change
-/
#guard_msgs in
#eval do
  threadTwins (externFrameCalled (some "core.objLoc[core.Cell](%c.0)")) (externFrameCalled none)
    (.frameCallee (nm ["toy", "touch"]))
  threadTwins (externFrameCalled (some "core.noLoc")) (externFrameCalled none)
    (.frameCallee (nm ["toy", "touch"]))
  threadTwins (indirect true) (indirect false) .frameIndirect
  threadTwins (heldConstant true) (heldConstant false) (.frameCallee (nm ["toy", "id"]))
  threadTwins (frozenGlobal true) (frozenGlobal false) (.frozenGlobalWrite (nm ["core", "varSet_count"]))
    (tgt := CoreFrozenCount.env) (framedRefused := false)

-- Each exit of a body that keeps the frozen fields also checks the rest of the target's world
-- law: a frozen global unchanged, here `keep`'s and `outer`'s `count`, and the counter not below
-- where the body started.
/--
info:       %Cell_value.frame.0 : base.Unit = core.assertFault(%forallInt.0)
      %List_elems.frame.0 : base.Unit = core.assertFault(%forallInt.1)
      %List_marks.frame.0 : base.Unit = core.assertFault(%forallInt.2)
      %count.frame.0 : base.Unit = core.assertFault(%kept.3)
      %next.frame.0 : base.Unit = core.assertFault(%grown.0)
      %Cell_value.frame.0 : base.Unit = core.assertFault(%forallInt.3)
      %List_elems.frame.0 : base.Unit = core.assertFault(%forallInt.4)
      %List_marks.frame.0 : base.Unit = core.assertFault(%forallInt.5)
      %count.frame.0 : base.Unit = core.assertFault(%kept.6)
      %next.frame.0 : base.Unit = core.assertFault(%grown.1)
facts: []
core round trip: same text
-/
#guard_msgs in
#eval threadsOver CoreFrozenCount.env (frozenGlobal false)
  (shown := fun l => (l.splitOn "core.assertFault").length > 1)

-- The lowering marks the stage it makes monitored where it ends an exit with a check, which
-- Dyn's engine does not run: a body with an empty frame (`core.kept`) and a called body without
-- one that makes a cell (`core.keptFrozen`); a module with neither stays exact.
#guard_msgs in
#eval show IO Unit from do
  for (text, monitored) in [(checked allocates, true), (unframed false, true), (heap, false)] do
    let .ok m ← Module.read CoreToy.env text "toy.dyn" | throw (.userError "does not read")
    match lower (sameOps CoreToy.env) (Lower.Stage.of m) with
    | .error e => throw (.userError s!"refused: {e}")
    | .ok s =>
      unless s.monitored == monitored && s.exact == !monitored do
        throw (.userError s!"monitored {s.monitored}, exact {s.exact}, expected monitored {monitored}")

/-- `f` returns the check's own result, of `core.kept` under an empty frame or of
`core.keptFrozen` without one: well formed, the check last in its exit block. -/
private def returnsCheck (op : String) := s!"module toy \{
  func @toy.f() -> base.Unit{if op == "kept" then "\n    writes()" else ""} \{
    entry.0():
      %frame.0 : base.Unit = core.{op}
      ret(%frame.0)
  }
}"

-- Where threading writes the check out, `f` returns `unit`, the `base.Unit` value, in place of
-- the check's own result: the threaded `f` for each.
/--
info: kept:
module toy {
  func @toy.f() -> base.Unit {
    entry.0():
      %next.0 : base.Int = core.varGet_next
      %Cell_value.0 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %List_elems.0 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %List_marks.0 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %count.0 : base.Int = core.varGet_count
      %Cell_value.1 : core.Map(core.Cell, base.Int) = core.varGet_Cell_value
      %forallInt.0 : base.Bool = core.forallInt {
        every.0(%index.0 : base.Int):
          %from.0 : base.Bool = core.le(0, %index.0)
          %under.0 : base.Bool = core.lt(%index.0, %next.0)
          %allocated.0 : base.Bool = core.boolAnd(%from.0, %under.0)
          %ref.0 : core.Cell = core.refCell(%index.0)
          %now.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.1, %ref.0)
          %was.0 : base.Int = core.mapSelect[core.Cell, base.Int](%Cell_value.0, %ref.0)
          %same.0 : base.Bool = core.same[base.Int](%now.0, %was.0)
          %later.0 : base.Bool = core.boolNot(%allocated.0)
          %kept.0 : base.Bool = core.boolOr(%later.0, %same.0)
          ret(%kept.0)
      }
      %Cell_value.frame.0 : base.Unit = core.assertFault(%forallInt.0)
      %List_elems.1 : core.Map(core.List, base.Sequence(base.Int)) = core.varGet_List_elems
      %forallInt.1 : base.Bool = core.forallInt {
        every.1(%index.1 : base.Int):
          %from.1 : base.Bool = core.le(0, %index.1)
          %under.1 : base.Bool = core.lt(%index.1, %next.0)
          %allocated.1 : base.Bool = core.boolAnd(%from.1, %under.1)
          %ref.1 : core.List = core.refList(%index.1)
          %now.1 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%List_elems.1, %ref.1)
          %was.1 : base.Sequence(base.Int) = core.mapSelect[core.List, base.Sequence(base.Int)](%List_elems.0, %ref.1)
          %same.1 : base.Bool = core.same[base.Sequence(base.Int)](%now.1, %was.1)
          %later.1 : base.Bool = core.boolNot(%allocated.1)
          %kept.1 : base.Bool = core.boolOr(%later.1, %same.1)
          ret(%kept.1)
      }
      %List_elems.frame.0 : base.Unit = core.assertFault(%forallInt.1)
      %List_marks.1 : core.Map(core.List, core.Map(base.String, base.Bool)) = core.varGet_List_marks
      %forallInt.2 : base.Bool = core.forallInt {
        every.2(%index.2 : base.Int):
          %from.2 : base.Bool = core.le(0, %index.2)
          %under.2 : base.Bool = core.lt(%index.2, %next.0)
          %allocated.2 : base.Bool = core.boolAnd(%from.2, %under.2)
          %ref.2 : core.List = core.refList(%index.2)
          %now.2 : core.Map(base.String, base.Bool) = core.mapSelect[core.List, core.Map(base.String, base.Bool)](%List_marks.1, %ref.2)
          %was.2 : core.Map(base.String, base.Bool) = core.mapSelect[core.List, core.Map(base.String, base.Bool)](%List_marks.0, %ref.2)
          %same.2 : base.Bool = core.same[core.Map(base.String, base.Bool)](%now.2, %was.2)
          %later.2 : base.Bool = core.boolNot(%allocated.2)
          %kept.2 : base.Bool = core.boolOr(%later.2, %same.2)
          ret(%kept.2)
      }
      %List_marks.frame.0 : base.Unit = core.assertFault(%forallInt.2)
      %count.1 : base.Int = core.varGet_count
      %kept.3 : base.Bool = core.same[base.Int](%count.1, %count.0)
      %count.frame.0 : base.Unit = core.assertFault(%kept.3)
      %next.1 : base.Int = core.varGet_next
      %grown.0 : base.Bool = core.le(%next.0, %next.1)
      %next.frame.0 : base.Unit = core.assertFault(%grown.0)
      ret(unit)
  }
}

keptFrozen:
module toy {
  func @toy.f() -> base.Unit {
    entry.0():
      %next.0 : base.Int = core.varGet_next
      %next.1 : base.Int = core.varGet_next
      %grown.0 : base.Bool = core.le(%next.0, %next.1)
      %next.frame.0 : base.Unit = core.assertFault(%grown.0)
      ret(unit)
  }
}
-/
#guard_msgs in
#eval show IO Unit from do
  for op in ["kept", "keptFrozen"] do
    let .ok m ← Module.read CoreToy.env (returnsCheck op) "toy.dyn" | throw (.userError "does not read")
    let .ok m := sourced m | throw (.userError "not well formed")
    match (Lower.Stage.of m).cases >>= (·.demote) with
    | .error e => throw (.userError s!"not demoted: {e}")
    | .ok demoted => match demoted.thread with
      | .error e => throw (.userError s!"{op}: {e}")
      | .ok t => IO.println s!"{op}:\n{t.stage.module}"

/-- `put` makes a cell and writes its frozen field in the next block, the cell passed there as
the block's parameter (`param`), or else in the block that makes it. -/
private def frozenAcross (param : Bool) := if param then "module toy {
  func @toy.put() -> base.Unit {
    entry.0():
      %fresh.0 : core.Cell = core.heapNew_Cell
      jump ^init.0(%fresh.0)
    init.0(%incoming.0 : core.Cell):
      %u.0 : base.Unit = core.heapSet_Cell_value(%incoming.0, 9)
      ret(%u.0)
  }
}" else "module toy {
  func @toy.put() -> base.Unit {
    entry.0():
      %fresh.0 : core.Cell = core.heapNew_Cell
      %u.0 : base.Unit = core.heapSet_Cell_value(%fresh.0, 9)
      ret(%u.0)
  }
}"

-- A frozen field written at an object the function makes is one it makes only where the write
-- names it: passed on as a block parameter, which demotion makes a cell, it is not followed.  The
-- twin writes it in the block that makes it, as threading also asks (`frozenWrite`).
/-- info: .toy.put:.init#0:2: .core.heapSet_Cell_value writes a frozen field of an object the function does not make, which nothing may change -/
#guard_msgs in
#eval threadTwins (frozenAcross true) (frozenAcross false)
  (.frozenFieldWrite (nm ["core", "heapSet_Cell_value"])) (tgt := CoreFrozenCell.env)

/-- `keep`, with an empty frame, writes its cell and returns from the arms of a branch, as a
demoted module the chain did not make may; or from blocks of their own. -/
private def armReturns (arms : Bool) := s!"module toy \{
  func @toy.keep(%c.0 : core.Cell, %b.0 : base.Bool) -> base.Int
    writes() \{
    entry.0(%c.0 : core.Cell, %b.0 : base.Bool):
      %u.0 : base.Unit = core.heapSet_Cell_value(%c.0, 7)
{if arms then "      branch(%b.0) ^_(1) ^_(0)" else "      branch(%b.0) ^one.0() ^zero.0()
    one.0():
      ret(1)
    zero.0():
      ret(0)"}
  }
}"

-- Through the entry check for a demoted module (`Stage.unforged`), a return from a branch's arm,
-- where no frame is checked, is refused; the lowering's checks pass each arm through a block of
-- its own (`Lower.checkExits`), so with them it threads, as do returns from blocks of their own.
/--
info: arms true, checked false: a function with an empty writes frame returns other than by a jump to its exit
arms true, checked true: threads
arms false, checked true: threads
-/
#guard_msgs in
#eval show IO Unit from do
  for (arms, checked, want) in [(true, false, some Lower.Thread.Reason.frameExitArm),
      (true, true, none), (false, true, none)] do
    let .ok m ← read (armReturns arms) | throw (.userError "does not read")
    let .ok m := sourced m >>= (if checked then framedOf else pure) |
      throw (.userError "not well formed")
    unless decide (DemotedUnder Core.keepsRegions m.raw) do throw (.userError "not demoted")
    let got := if h : DemotedUnder Core.keepsRegions m.raw then
        match (Lower.Stage.first m h).unforged with
        | .error e => some e.reason
        | .ok s => match s.thread with
          | .error e => some e.reason
          | .ok _ => none
      else none
    unless got == want do throw (.userError s!"arms {arms}, checked {checked}: {got.map toString}")
    IO.println s!"arms {arms}, checked {checked}: {(got.map toString).getD "threads"}"

/-! ## Case lowering and demotion, as the chain's stages

Refused for their reasons beside an accepted twin: a block parameter of a type without a default;
a reference that is no private cell.  (A quantifier in a body and a loop invariant keep their
regions through case lowering and demotion: `StrataDynTest/Lower/BinderTest.lean`, which also has
what case lowering refuses, and below, "Loop invariants through case lowering, demotion and
threading".) -/

/-- Fail unless case lowering and demotion refuse `refused` for a reason `reason` holds of,
printing the refusal, and take `twin`. -/
private def chainTwins (refused twin : String) (reason : Lower.Pipeline.Reason → Bool) : IO Unit := do
  let verdict (text : String) : IO (Except Lower.Pipeline.Error Unit) := do
    match ← read text with
    | .error e => throw (.userError e)
    | .ok m => return ((Lower.Stage.of m).cases >>= (·.demote)).map fun _ => ()
  match ← verdict refused with
  | .error e =>
    unless reason e.reason do throw (.userError s!"refused for another reason: {e}")
    IO.println e
  | .ok () => throw (.userError "not refused")
  match ← verdict twin with
  | .ok () => pure ()
  | .error e => throw (.userError s!"the twin is refused: {e}")

/-- `f`'s body, between its entry and its return of `0`. -/
private def body (params instrs : String) : String := s!"module toy \{
  func @toy.f({params}) -> base.Int \{
    entry.0({params}):
{instrs}      ret(0)
  }
}"

-- A quantifier in a body keeps its regions through case lowering and demotion, as a loop
-- invariant does (below, and `StrataDynTest/Lower/BinderTest.lean`).

-- A case on the base's `Unit`, whose constructor shares its last name with `core.Value`'s
-- `unit`: case lowering applies the accessors the target declares of `base.Unit`, not
-- `core.Value`'s tester of the same name.
/-- info: lowers -/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read "module toy {
  func @toy.f(%u.0 : base.Unit) -> base.Int {
    entry.0(%u.0 : base.Unit):
      base.Unit.case(%u.0) ^k.0()
    k.0():
      ret(0)
  }
}" | throw (.userError "does not read")
  match (Lower.Stage.of m).cases >>= (·.demote) with
  | .ok _ => IO.println "lowers"
  | .error e => IO.println e

/-- A block parameter of the type `type`. -/
private def passed (type : String) : String := s!"module toy \{
  func @toy.f(%m.0 : {type}) -> base.Int \{
    entry.0(%m.0 : {type}):
      jump ^next.0(%m.0)
    next.0(%p.0 : {type}):
      ret(0)
  }
}"

/--
info: .toy.f: demote: .toy.f: the type of %.p#0, a parameter of ^.next#0, has no default: no literal Core can write, and no constructor of placeholders at most 8 deep
-/
#guard_msgs in
#eval chainTwins (passed "core.Map(base.String, base.Bool)") (passed "base.Int")
  (· matches .demote #[(_, .noDefault _ _)])

/-- info: .toy.f: demote: .toy.f: a reference of the function is not a private cell -/
#guard_msgs in
#eval chainTwins "module toy {
  func @toy.f(%r.0 : base.Ref(base.Int)) -> base.Int {
    entry.0(%r.0 : base.Ref(base.Int)):
      %v.0 : base.Int = base.refGet[base.Int](%r.0)
      ret(%v.0)
  }
}" "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %r.0 : base.Ref(base.Int) = base.refNew[base.Int](%x.0)
      %v.0 : base.Int = base.refGet[base.Int](%r.0)
      ret(%v.0)
  }
}" (· matches .demote #[(_, .notPrivate)])

/-! ## Loops

A loop's blocks are the natural loops of its back edges (mainline's), the blocks whose writes the
verifier's cut at its head havocs (`CFGLoopElim`): here the inner loop's head dominates the
outer loop's latch, which reaches it again only through the outer loop's head, so that latch is in
the outer loop only. -/

/--
info: .outer#0: [.outer#0, .inner#0, .step#0, .after#0] is the natural loop: true
.inner#0: [.inner#0, .step#0] is the natural loop: true
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read "module toy {
  func @toy.f(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      jump ^outer.0()
    outer.0():
      %a.0 : base.Bool = core.gt(%n.0, 0)
      branch(%a.0) ^inner.0() ^done.0()
    inner.0():
      %b.0 : base.Bool = core.gt(%n.0, 1)
      branch(%b.0) ^step.0() ^after.0()
    step.0():
      jump ^inner.0()
    after.0():
      jump ^outer.0()
    done.0():
      ret(0)
  }
}" | throw (.userError "does not read")
  let some fn := m.raw.funcs[0]? | throw (.userError "no function")
  let bs := fn.blocks.toList
  for loop in Lower.loops fn.blocks do
    let natural := ((Body.backEdges bs).filter (·.2 == loop.head)).flatMap fun (u, h) =>
      Body.loopBlocks bs u h
    let mine := loop.blocks.toList.map (·.label)
    IO.println s!"{loop.head.name.escaped}: {mine.map (·.name.escaped)} is the natural loop: \
      {natural.all mine.contains && mine.all natural.contains}"

/-! ## Loop invariants through case lowering, demotion and threading

A head's loop invariants stay first in its block through case lowering and demotion, and each
reads a demoted parameter of the head from its cell, at any depth of its region, as the head is
entered (`Strata.Dyn.demoteBy`); the head's own reads come after them.  The parameters `x` and `y`
swap on the back edge, so the values distinguish the entry from a later visit. -/

/-- `f n` swaps `x` and `y`, from `1` and `2`, `n` times; its head states `x + y = 3`, true at
every visit, `x < y`, true only on entry, and, under a quantifier, `x = x`. -/
private def swapped : String := "module toy {
  func @toy.f(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      %one.0 : base.Int = const 1
      %two.0 : base.Int = const 2
      jump ^head.0(%one.0, %two.0, %n.0)
    head.0(%x.0 : base.Int, %y.0 : base.Int, %k.0 : base.Int):
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %s.0 : base.Int = core.add(%x.0, %y.0)
          %ok.0 : base.Bool = core.eq(%s.0, 3)
          ret(%ok.0)
      }
      %inv.1 : base.Unit = base.loopInvariant {
        inv.1():
          %lt.0 : base.Bool = core.lt(%x.0, %y.0)
          ret(%lt.0)
      }
      %inv.2 : base.Unit = base.loopInvariant {
        inv.2():
          %all.0 : base.Bool = core.forallInt {
            q.0(%i.0 : base.Int):
              %same.0 : base.Bool = core.eq(%x.0, %x.0)
              ret(%same.0)
          }
          ret(%all.0)
      }
      %more.0 : base.Bool = core.gt(%k.0, 0)
      branch(%more.0) ^body.0() ^done.0()
    body.0():
      %k.1 : base.Int = core.sub(%k.0, 1)
      jump ^head.0(%y.0, %x.0, %k.1)
    done.0():
      ret(%x.0)
  }
}"

/-- The lines of `m`'s block `head` up to its first instruction after its loop invariants. -/
private def headLines {β : Type} [HasAttrs β] (m : Module CoreToy.env β) (head : String) : String :=
  let lines := (toString m).splitOn "\n"
  let start := (lines.findIdx? (·.startsWith s!"    {head}(")).getD 0
  let after := (lines.drop (start + 1)).findIdx? fun l =>
    l.startsWith "      %" && !(l.splitOn "= base.loopInvariant").length > 1
  "\n".intercalate (lines.extract start (start + (after.getD 0) + 2))

/--
info:     head.0():
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %x.1 : base.Int = base.refGet[base.Int](%x.cell.0)
          %y.1 : base.Int = base.refGet[base.Int](%y.cell.0)
          %s.0 : base.Int = core.add(%x.1, %y.1)
          %ok.0 : base.Bool = core.eq(%s.0, 3)
          ret(%ok.0)
      }
      %inv.1 : base.Unit = base.loopInvariant {
        inv.1():
          %x.2 : base.Int = base.refGet[base.Int](%x.cell.0)
          %y.2 : base.Int = base.refGet[base.Int](%y.cell.0)
          %lt.0 : base.Bool = core.lt(%x.2, %y.2)
          ret(%lt.0)
      }
      %inv.2 : base.Unit = base.loopInvariant {
        inv.2():
          %x.3 : base.Int = base.refGet[base.Int](%x.cell.0)
          %all.0 : base.Bool = core.forallInt {
            q.0(%i.0 : base.Int):
              %same.0 : base.Bool = core.eq(%x.3, %x.3)
              ret(%same.0)
          }
          ret(%all.0)
      }
      %x.0 : base.Int = base.refGet[base.Int](%x.cell.0)
.toy.f	.toy.f!.head#0	0	.toy.f!property.inv#0	source
.toy.f	.toy.f!.head#0	1	.toy.f!property.inv#1	source
.toy.f	.toy.f!.head#0	2	.toy.f!property.inv#2	source
f(0): dyn returned 1, core returned 1
f(1): dyn returned 2, core stopped at the invariant .toy.f!property.inv#1 @.toy.f ^.head#0
f(2): dyn returned 1, core stopped at the invariant .toy.f!property.inv#1 @.toy.f ^.head#0
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← read swapped | IO.println "unread"
  match threadOf m with
  | .error e => IO.println e
  | .ok t =>
    IO.println (headLines t.stage.module "head.0")
    match ToyCore.premised (t.toCore (onlyUsedTypes := true)) with
    | .error e => IO.println e
    | .ok c =>
      IO.print c.catalogText
      for n in [0, 1, 2] do runBoth m c "f" #[.int n]

/-! ## A computation that faults before a gap

The loop-head pass makes the gap's region compute every leading computation since the gap
before it, so a selector that faults before the gap is reached fails first, as a fault, as it
does in the module before the pass; after the gap, the gap fails first. -/

/-- `f a b` counts `b` down; its head reads `b`'s integer, a selector that faults on another
value, and states the gap that `a` is an integer, `selectorFirst` says which first. -/
private def gapped (selectorFirst : Bool) : String :=
  let selector := "      %x.0 : base.Int = core.getInteger_value(%b.1)\n"
  let gap := "      %ia.0 : base.Bool = core.isInteger(%a.1)
      %g.0 : base.Unit = core.assertUnmodelled(%ia.0)
      %h.0 : base.Unit = core.assumeLowering(%ia.0)\n"
  s!"module toy \{
  func @toy.f(%a.0 : core.Value, %b.0 : core.Value) -> base.Int \{
    entry.0(%a.0 : core.Value, %b.0 : core.Value):
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : core.Value):
{if selectorFirst then selector ++ gap else gap ++ selector}      %pos.0 : base.Bool = core.gt(%x.0, 0)
      branch(%pos.0) ^body.0() ^done.0()
    body.0():
      %y.0 : base.Int = core.sub(%x.0, 1)
      %r.0 : core.Value = core.integer(%y.0)
      jump ^head.0(%a.1, %r.0)
    done.0():
      ret(0)
  }
}"

/--
info:     head.0(%a.1 : core.Value, %b.1 : core.Value):
      %g.0 : base.Unit = base.loopInvariant {
        inv.0():
          %x.1 : base.Int = core.getInteger_value(%b.1)
          %ia.1 : base.Bool = core.isInteger(%a.1)
          ret(%ia.1)
      }
      %x.0 : base.Int = core.getInteger_value(%b.1)
.toy.f	.toy.f!.head#0	0	.toy.f!fault.g#0	lowering
.toy.f	.toy.f!.head#0	1	.toy.f!unmodelled.g#0	gap
f($dyn.ctor.core.exceptional, $dyn.ctor.core.exceptional): dyn failed fault, core stopped at the invariant .toy.f!fault.g#0 @.toy.f ^.head#0
f($dyn.ctor.core.exceptional, $dyn.ctor.core.integer(2)): dyn failed unmodelled, core stopped at the invariant .toy.f!unmodelled.g#0 @.toy.f ^.head#0
f($dyn.ctor.core.integer(1), $dyn.ctor.core.exceptional): dyn failed fault, core stopped at the invariant .toy.f!fault.g#0 @.toy.f ^.head#0
    head.0(%a.1 : core.Value, %b.1 : core.Value):
      %g.0 : base.Unit = base.loopInvariant {
        inv.0():
          %ia.1 : base.Bool = core.isInteger(%a.1)
          ret(%ia.1)
      }
      %x.0 : base.Int = core.getInteger_value(%b.1)
.toy.f	.toy.f!.head#0	0	.toy.f!unmodelled.g#0	gap
f($dyn.ctor.core.exceptional, $dyn.ctor.core.exceptional): dyn failed unmodelled, core stopped at the invariant .toy.f!unmodelled.g#0 @.toy.f ^.head#0
f($dyn.ctor.core.exceptional, $dyn.ctor.core.integer(2)): dyn failed unmodelled, core stopped at the invariant .toy.f!unmodelled.g#0 @.toy.f ^.head#0
f($dyn.ctor.core.integer(1), $dyn.ctor.core.exceptional): dyn failed fault, core failed fault
-/
#guard_msgs in
#eval show IO Unit from do
  for selectorFirst in [true, false] do
    let .ok m ← read (gapped selectorFirst) | IO.println "unread"
    if h : NoSuccessors m.raw then
      match (Lower.Stage.of m).next m h |>.invariants with
      | .error e => IO.println (toString e)
      | .ok s =>
        IO.println (headLines s.module "head.0")
        match (s.cases >>= (·.demote)).mapError toString >>= fun d => (d.thread).mapError toString with
        | .error e => IO.println e
        | .ok t =>
          match ToyCore.premised (t.toCore (onlyUsedTypes := true)) with
          | .error e => IO.println e
          | .ok c =>
            IO.print c.catalogText
            let exc : Input := .value .exceptional
            for inputs in [#[exc, exc], #[exc, (.value (.integer 2))], #[(.value (.integer 1)), exc]] do
              runBoth m c "f" inputs
    else IO.println "successors"

/-- Read `text`, make its loop heads' items loop invariants, print the head `head` after the pass
and the catalog of the program, and run each input on the module before the pass and on the one
after it against Core's run: the second skips what the pass promoted, the monitor checks it. -/
private def promoted (text : String) (inputs : List (Array Input)) : IO Unit := do
  let .ok m ← read text | IO.println "unread"
  if h : NoSuccessors m.raw then
    match (Lower.Stage.of m).next m h |>.invariants with
    | .error e => IO.println (toString e)
    | .ok s =>
      IO.println (headLines s.module "head.0")
      match (s.cases >>= (·.demote)).mapError toString >>= fun d => (d.thread).mapError toString with
      | .error e => IO.println e
      | .ok t =>
        match ToyCore.premised (t.toCore (onlyUsedTypes := true)) with
        | .error e => IO.println e
        | .ok c =>
          IO.print c.catalogText
          for i in inputs do
            IO.print "before: "; runBoth m c "f" i
            IO.print "after: "; runBoth s.module c "f" i
  else IO.println "successors"

/-- `f a b` counts `b` down from an integer; its head states the fact `cond`, and computes
`b`'s integer, a selector, which it reads only if `selectorUsed`, `selectorFirst` before the fact. -/
private def withFact (cond : String) (selectorFirst selectorUsed : Bool) : String :=
  let selector := "      %dead.0 : base.Int = core.getInteger_value(%a.1)\n"
  let fact := s!"      %p.0 : base.Bool = {cond}
      %f.0 : base.Unit = core.assertFault(%p.0)
      %g.0 : base.Unit = core.assumeFact(%p.0)\n"
  s!"module toy \{
  func @toy.f(%a.0 : core.Value, %b.0 : base.Int) -> base.Int \{
    entry.0(%a.0 : core.Value, %b.0 : base.Int):
      jump ^head.0(%a.0, %b.0)
    head.0(%a.1 : core.Value, %b.1 : base.Int):
{if selectorFirst then selector ++ fact else fact ++ selector}      %pos.0 : base.Bool = core.gt(%b.1, 0)
      branch(%pos.0) ^body.0() ^done.0()
    body.0():
      %y.0 : base.Int = core.sub(%b.1, 1)
      jump ^head.0(%a.1, %y.0)
    done.0():
      ret({if selectorUsed then "%dead.0" else "0"})
  }
}"

-- A selector nothing reads keeps its check, before a true fact or after it: it faults on an
-- exceptional `a` as before the pass, and returns on an integer.
/--
info:     head.0(%a.1 : core.Value, %b.1 : base.Int):
      %f.0 : base.Unit = base.loopInvariant {
        inv.0():
          %p.1 : base.Bool = core.ge(%b.1, -1)
          ret(%p.1)
      }
      %dead.0 : base.Int = core.getInteger_value(%a.1)
.toy.f	.toy.f!.head#0	0	.toy.f!fault.f#0	fact
before: f($dyn.ctor.core.exceptional, 1): dyn failed fault, core failed fault
after: f($dyn.ctor.core.exceptional, 1): dyn failed fault, core failed fault
before: f($dyn.ctor.core.integer(3), 1): dyn returned 0, core returned 0
after: f($dyn.ctor.core.integer(3), 1): dyn returned 0, core returned 0
    head.0(%a.1 : core.Value, %b.1 : base.Int):
      %f.0 : base.Unit = base.loopInvariant {
        inv.0():
          %p.1 : base.Bool = core.ge(%b.1, -1)
          ret(%p.1)
      }
      %dead.0 : base.Int = core.getInteger_value(%a.1)
.toy.f	.toy.f!.head#0	0	.toy.f!fault.f#0	fact
before: f($dyn.ctor.core.exceptional, 1): dyn failed fault, core failed fault
after: f($dyn.ctor.core.exceptional, 1): dyn failed fault, core failed fault
before: f($dyn.ctor.core.integer(3), 1): dyn returned 0, core returned 0
after: f($dyn.ctor.core.integer(3), 1): dyn returned 0, core returned 0
-/
#guard_msgs in
#eval do
  let exc : Input := .value .exceptional
  for selectorFirst in [true, false] do
    promoted (withFact "core.ge(%b.1, -1)" selectorFirst false)
      [#[exc, .int 1], #[.value (.integer 3), .int 1]]

-- A false fact: before the pass Dyn's engine faults at it; after it, Dyn's engine skips the loop
-- invariant it became and returns; Core's run stops at it.
/--
info:     head.0(%a.1 : core.Value, %b.1 : base.Int):
      %f.0 : base.Unit = base.loopInvariant {
        inv.0():
          %p.1 : base.Bool = core.lt(%b.1, 0)
          ret(%p.1)
      }
      %dead.0 : base.Int = core.getInteger_value(%a.1)
.toy.f	.toy.f!.head#0	0	.toy.f!fault.f#0	fact
before: f($dyn.ctor.core.integer(3), 1): dyn failed fault, core stopped at the invariant .toy.f!fault.f#0 @.toy.f ^.head#0
after: f($dyn.ctor.core.integer(3), 1): dyn returned 3, core stopped at the invariant .toy.f!fault.f#0 @.toy.f ^.head#0
-/
#guard_msgs in
#eval promoted (withFact "core.lt(%b.1, 0)" true true) [#[.value (.integer 3), .int 1]]

-- A free quantifier, which a checked region refuses, ends the head's leading instructions: the fact
-- after it stays a pair of statements, and the module converts.
/--
info:     head.0(%a.1 : core.Value, %b.1 : base.Int):
      %dead.0 : base.Int = core.getInteger_value(%a.1)
-/
#guard_msgs in
#eval promoted ((withFact "core.ge(%b.1, -1)" true true).replace
  "      %dead.0 : base.Int = core.getInteger_value(%a.1)\n"
  "      %dead.0 : base.Int = core.getInteger_value(%a.1)
      %all.0 : base.Bool = core.forallIntFree {
        q.0(%i.0 : base.Int):
          %t.0 : base.Bool = core.ge(%i.0, %i.0)
          ret(%t.0)
      }\n") []

/-- `f n` makes a cell, then adds one to its field `n` times; its head states, as the source,
`cond` of the field, read through the heap. -/
private def fieldLoop (cond : String) : String := s!"module toy \{
  func @toy.f(%n.0 : base.Int) -> base.Int \{
    entry.0(%n.0 : base.Int):
      %c.0 : core.Cell = core.heapNew_Cell
      jump ^head.0(%n.0)
    head.0(%k.0 : base.Int):
      %inv.0 : base.Unit = base.loopInvariant \{
        inv.0():
          %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
          %ok.0 : base.Bool = {cond}
          ret(%ok.0)
      }
      %more.0 : base.Bool = core.gt(%k.0, 0)
      branch(%more.0) ^body.0() ^done.0()
    body.0():
      %w.0 : base.Int = core.heapGet_Cell_value(%c.0)
      %w.1 : base.Int = core.add(%w.0, 1)
      %u.0 : base.Unit = core.heapSet_Cell_value(%c.0, %w.1)
      %k.1 : base.Int = core.sub(%k.0, 1)
      jump ^head.0(%k.1)
    done.0():
      %r.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%r.0)
  }
}"

-- Through the whole chain (`Pipeline.toCore`): the field read in the source's invariant reads the
-- field's map as the head is entered, so `value < 1` holds on entry and fails at the second visit.
/--
info: .toy.f	.toy.f!.head#0	0	.toy.f!property.inv#0	source
.toy.f	.toy.f!.head#0	1	.toy.f!fault.loop_counter#0	lowering
.toy.f	.toy.f!.head#0	2	.toy.f!fault.Cell_value.loop_kept#0	lowering
f(0): dyn returned 0, core returned 0
f(2): dyn returned 2, core returned 2
.toy.f	.toy.f!.head#0	0	.toy.f!property.inv#0	source
.toy.f	.toy.f!.head#0	1	.toy.f!fault.loop_counter#0	lowering
.toy.f	.toy.f!.head#0	2	.toy.f!fault.Cell_value.loop_kept#0	lowering
f(0): dyn returned 0, core returned 0
f(2): dyn returned 2, core stopped at the invariant .toy.f!property.inv#0 @.toy.f ^.head#0
-/
#guard_msgs in
#eval show IO Unit from do
  for cond in ["core.ge(%v.0, 0)", "core.lt(%v.0, 1)"] do
    let .ok m ← read (fieldLoop cond) | IO.println "unread"
    match Lower.Pipeline.toCore ownOps m (onlyUsedTypes := true) with
    | .error e => IO.println (toString e)
    | .ok (_, c) =>
      IO.ofExcept (ToyCore.premises c)
      IO.print c.catalogText
      for n in [0, 2] do runBoth m c "f" #[.int n]

-- The checks the lowering puts at a body's exits carry the mark to the Core statements
-- (`Pipeline.toCoreSited`, `Lower.Sited.exitCheck`): `keep`'s, an empty frame's at each of its
-- returns, and no other statement, such as a loop's.
/--
info: marked: 10, each a frame's check: true
unmarked frame checks: 0 of 0
marked: 0, each a frame's check: true
unmarked frame checks: 0 of 6
-/
#guard_msgs in
#eval show IO Unit from do
  for text in [armReturns false, fieldLoop "core.ge(%v.0, 0)"] do
  let .ok m ← read text | throw (.userError "does not read")
  match Lower.Pipeline.toCoreSited ownOps m (onlyUsedTypes := true) with
  | .error e => IO.println (toString e)
  | .ok (_, c) =>
    let frame (st : Convert.Statement (Lower.Sited Info)) : Bool := (st.label.splitOn ".frame#").length > 1
    let (marked, unmarked) := c.statements.partition (·.origin.exitCheck)
    IO.println s!"marked: {marked.size}, each a frame's check: {marked.all frame}"
    IO.println s!"unmarked frame checks: {(unmarked.filter frame).size} of {unmarked.size}"

end Strata.Dyn.ThreadTest
