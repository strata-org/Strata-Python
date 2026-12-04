/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.ToyEnv
public import StrataDyn.Core.Shaped
public import StrataDyn.Core.Accessors
public import StrataDyn.DDMRead
public import StrataDyn.Exec.Run
import StrataDyn.Env.WF
meta import StrataDynTest.Lower.ToyEnv
meta import StrataDyn.Core.Shaped
meta import StrataDyn.Core.Accessors
meta import StrataDyn.DDMRead
meta import StrataDyn.Exec.Run
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-! # The toys' target

What `#dyn_core_env CoreToy for Toy` declares, and that it is Core-shaped.  The accessor index
holds each tester under the datatype the environment declares it of: `core.isUnit` is the
policy's `Value.unit`, although the base's `Unit` has a constructor `unit` too.  A policy under
which two declarations would get one name is refused.  The heap instructions run on Dyn's
engine: a module allocates, writes through one name and reads through another; a read of a new
list's sequence out of range faults, and so does a read of a cell no allocation made; a
selector on the other constructor faults.
-/

namespace Strata.Dyn.LowerTest

/--
info: type core.Cell ↦ CoreToy.Cell.Val (generated)
type core.List ↦ CoreToy.List.Val (generated)
type core.Value ↦ CoreToy.Value.Val (generated)
op core.refCell: derived constructor of core.Cell
op core.Cell.case: derived case of core.Cell
op core.refList: derived constructor of core.List
op core.List.case: derived case of core.List
op core.integer: derived constructor of core.Value
op core.exceptional: derived constructor of core.Value
op core.unit: derived constructor of core.Value
op core.Value.case: derived case of core.Value
op core.isRefCell ↦ CoreToyRules.isRefCell (pure)
op core.getRefCell_addr ↦ CoreToyRules.getRefCell_addr
op core.isRefList ↦ CoreToyRules.isRefList (pure)
op core.getRefList_addr ↦ CoreToyRules.getRefList_addr
op core.isInteger ↦ CoreToyRules.isInteger (pure)
op core.getInteger_value ↦ CoreToyRules.getInteger_value
op core.isExceptional ↦ CoreToyRules.isExceptional (pure)
op core.isUnit ↦ CoreToyRules.isUnit (pure)
op core.initialValue ↦ CoreToyRules.initialValue (pure)
op core.heapNew_Cell ↦ CoreToyRules.heapNew_Cell
op core.heapGet_Cell_value ↦ CoreToyRules.heapGet_Cell_value
op core.heapSet_Cell_value ↦ CoreToyRules.heapSet_Cell_value
op core.heapNew_List ↦ CoreToyRules.heapNew_List
op core.heapGet_List_elems ↦ CoreToyRules.heapGet_List_elems
op core.heapSet_List_elems ↦ CoreToyRules.heapSet_List_elems
op core.heapGet_List_marks ↦ CoreToyRules.heapGet_List_marks
op core.heapSet_List_marks ↦ CoreToyRules.heapSet_List_marks
op core.varGet_next ↦ CoreToyRules.varGet_next
op core.varSet_next ↦ CoreToyRules.varSet_next
op core.varGet_Cell_value ↦ CoreToyRules.varGet_Cell_value
op core.varSet_Cell_value ↦ CoreToyRules.varSet_Cell_value
op core.varGet_List_elems ↦ CoreToyRules.varGet_List_elems
op core.varSet_List_elems ↦ CoreToyRules.varSet_List_elems
op core.varGet_List_marks ↦ CoreToyRules.varGet_List_marks
op core.varSet_List_marks ↦ CoreToyRules.varSet_List_marks
op core.varGet_count ↦ CoreToyRules.varGet_count
op core.varSet_count ↦ CoreToyRules.varSet_count
op core.mapConst_String ↦ CoreToyRules.mapConst_String (pure)
op core.mapConst_Cell ↦ CoreToyRules.mapConst_Cell (pure)
op core.mapConst_List ↦ CoreToyRules.mapConst_List (pure)
0 missing, and 0 in ancestors
-/
#guard_msgs in
#dyn_coverage CoreToy

#guard Core.CoreShaped CoreToy.env

private def nm (parts : List String) : Name := parts.foldl .str .base

#guard ((Core.Accessors.ofPolicy CoreToy.env toyPolicy).testers[nm ["core", "isUnit"]]?.map
  (·.datatype)) == some (nm ["core", "Value"])

#guard ((Core.Accessors.ofPolicy CoreToy.env toyPolicy).selectors[nm ["core", "getInteger_value"]]?.map
  (·.ctor.name)) == some (nm ["core", "integer"])

#guard ((Core.Accessors.ofPolicy CoreToy.env toyPolicy).initials[nm ["core", "initialValue"]]?)
  == some (nm ["core", "Value"])

/-! ## A target of another namespace

The vocabulary declares the testers and selectors of the base's `Except` under its own
namespace, whatever the policy calls the target's.  Under `other`, whose value has constructors
`ok` and `error` too, the index holds each pair apart: `core.isOk`, `core.isError`,
`core.getOk_value` and `core.getError_err` of `base.ok` and `base.error`, and `other.isOk`,
`other.isError` and `other.getError_err` of `other.ok` and `other.error`, beside `other.isUnit`
of `other.unit`.  Under `core`, the same `core.isOk`. -/

private def otherIx : Core.Accessors :=
  Core.Accessors.ofPolicy OtherToy.env (Core.Target.policy OtherToy.env)

#guard (otherIx.testers[nm ["core", "isOk"]]?.map (·.name)) == some (nm ["base", "ok"])
#guard (otherIx.testers[nm ["core", "isError"]]?.map (·.name)) == some (nm ["base", "error"])
#guard (otherIx.selectors[nm ["core", "getOk_value"]]?.map (·.ctor.name)) ==
  some (nm ["base", "ok"])
#guard (otherIx.selectors[nm ["core", "getError_err"]]?.map (·.ctor.name)) ==
  some (nm ["base", "error"])
#guard (otherIx.testers[nm ["other", "isOk"]]?.map (·.name)) == some (nm ["other", "ok"])
#guard (otherIx.testers[nm ["other", "isError"]]?.map (·.name)) == some (nm ["other", "error"])
#guard (otherIx.selectors[nm ["other", "getError_err"]]?.map (·.ctor.name)) ==
  some (nm ["other", "error"])
#guard (otherIx.testers[nm ["other", "isUnit"]]?.map (·.datatype)) == some (nm ["other", "Value"])

#guard ((Core.Accessors.ofPolicy CoreToy.env toyPolicy).testers[nm ["core", "isOk"]]?.map
  (·.name)) == some (nm ["base", "ok"])

/-! ## A constructor named as a tester

A value whose one constructor is `isUnit (u : base.Unit)`: the target declares
`core.isUnit : base.Unit → core.Value`, a constructor on the base's `Unit`, which no tester of
`base.unit` is.  The index holds no tester under that name; the constructor's own tester,
`core.isIsUnit`, is of it. -/

#dyn_core_env UnitCtorToy for Toy (policy := { toyPolicy with
  primitives := #[(Toy.Value.name, .datatype {
    name := "Value"
    ctors := #[{ name := "isUnit",
                 fields := #[{ name := "u", type := .app Base.Unit.name #[] }] }] })] })

private def unitCtorIx : Core.Accessors :=
  Core.Accessors.ofPolicy UnitCtorToy.env (Core.Target.policy UnitCtorToy.env)

#guard (unitCtorIx.testers[nm ["core", "isUnit"]]?).isNone
#guard (unitCtorIx.testers[nm ["core", "isIsUnit"]]?.map (·.name)) == some (nm ["core", "isUnit"])

/-! ## A policy whose names collide

The field `value` of `Cell` is the state variable `Cell_value`, and so is the global of that
name: the generator refuses two state variables of one name, before the environment would
declare `core.varGet_Cell_value` twice. -/

private def collidingPolicy : Core.Policy :=
  { toyPolicy with globals := #[{ name := "Cell_value", type := .app Base.Int.name #[] }] }

/--
error: two of the target's state variables are named `Cell_value`: the allocation counter, the fields' maps and the globals each need a name of their own
-/
#guard_msgs in
#dyn_core_env CoreColliding for Toy (policy := collidingPolicy)

/-! Every name the target declares is a join of last components, so two parts of a policy can
ask for one; each declares into the target's namespace, beside the vocabulary, so the
environment refuses the second, whatever parts the two names come from.  Testers whose
constructors differ only in case: -/

private def valueWith (ctors : Array Core.Policy.Ctor) : Core.Policy :=
  { toyPolicy with primitives := #[(Toy.Value.name, .datatype { name := "Value", ctors })] }

/--
error: `core.isFoo` is already declared
---
error: the generated environment does not elaborate; see the errors above
-/
#guard_msgs in
#dyn_core_env CoreTesters for Toy (policy := valueWith #[{ name := "foo" }, { name := "Foo" }])

/-! Selectors whose constructor and field split one name at another underscore: -/

/--
error: `core.getA_b_c` is already declared
---
error: the generated environment does not elaborate; see the errors above
-/
#guard_msgs in
#dyn_core_env CoreSelectors for Toy (policy := valueWith #[
  { name := "a_b", fields := #[{ name := "c", type := .app Base.Int.name #[] }] },
  { name := "a", fields := #[{ name := "b_c", type := .app Base.Int.name #[] }] }])

/-! Fields of two object types, split likewise: -/

/--
error: two of the target's state variables are named `A_b_c`: the allocation counter, the fields' maps and the globals each need a name of their own
-/
#guard_msgs in
#dyn_core_env CoreFields for Toy (policy := { toyPolicy with objects := #[
  { name := "A", fields := #[{ name := "b_c", type := .app Base.Int.name #[] }] },
  { name := "A_b", fields := #[{ name := "c", type := .app Base.Int.name #[] }] }] })

/-! A global named as the allocation counter: -/

/--
error: two of the target's state variables are named `next`: the allocation counter, the fields' maps and the globals each need a name of their own
-/
#guard_msgs in
#dyn_core_env CoreCounter for Toy (policy := { toyPolicy with
  globals := #[{ name := "next", type := .app Base.Int.name #[] }] })

/-! An object type named as the representation datatype: -/

/--
error: `core.Value`, the reference type of the object `Value`, is also the datatype of the constructors `integer`, `exceptional`, `unit`: an object's reference type is its own, of the one constructor `core.refValue` holding the address
-/
#guard_msgs in
#dyn_core_env CoreObject for Toy (policy := { toyPolicy with
  objects := #[{ name := "Value", fields := #[] }] })

/-! ## Running the rules -/

open Strata.Dyn.Exec

/-- What a run of `out` is seen to do. -/
private def observe (out : Outcome CoreToySem.model) : String :=
  match out.result with
  | .fault f => s!"fault {(repr f).pretty}"
  | .ok _ =>
    match out.read? Int with
    | some n => s!"returned {n}"
    | none => "unexpected"

/-- Read `text` over `CoreToy.env` and run `f` on each of `inputs`. -/
private def run (text : String) (f : List String) (inputs : List Int) : IO Unit := do
  match ← Module.read CoreToy.env text "t.dyn" with
  | .error e => IO.println e
  | .ok m =>
    match prepare CoreToySem.model m (nm f) with
    | .error e => IO.println s!"does not prepare: {repr e}"
    | .ok ⟨_, wf, index⟩ =>
      for x in inputs do
        let out := runPrepared wf index #[CoreToySem.model.arg x Run] 1000 fun _ => 0
        IO.println s!"{x}: {observe out}"

/-- `main x` allocates a cell and a list, writes `x` to the cell through `put`'s name for it,
reads it back through `get`'s, puts it in the list's sequence, and returns it plus the sequence's
length; `fresh` reads the first element of a new list's sequence; `dangling` reads a cell no
allocation made; `wrong` reads the integer of the exceptional value. -/
private def heap := "module heap {
  func @heap.get(%c.0 : core.Cell) -> base.Int {
    entry.0(%c.0 : core.Cell):
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.0)
  }
  func @heap.put(%c.0 : core.Cell, %v.0 : base.Int) -> base.Unit {
    entry.0(%c.0 : core.Cell, %v.0 : base.Int):
      %u.0 : base.Unit = core.heapSet_Cell_value(%c.0, %v.0)
      ret(%u.0)
  }
  func @heap.main(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %c.0 : core.Cell = core.heapNew_Cell
      %l.0 : core.List = core.heapNew_List
      %u.0 : base.Unit = base.callCode[[core.Cell, base.Int], base.Unit](@heap.put, %c.0, %x.0)
      %y.0 : base.Int = base.callCode[[core.Cell], base.Int](@heap.get, %c.0)
      %s.0 : base.Sequence(base.Int) = core.heapGet_List_elems(%l.0)
      %s.1 : base.Sequence(base.Int) = core.seqBuild[base.Int](%s.0, %y.0)
      %u.1 : base.Unit = core.heapSet_List_elems(%l.0, %s.1)
      %t.0 : base.Sequence(base.Int) = core.heapGet_List_elems(%l.0)
      %len.0 : base.Int = core.seqLength[base.Int](%t.0)
      %r.0 : base.Int = core.add(%y.0, %len.0)
      ret(%r.0)
  }
  func @heap.fresh(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %l.0 : core.List = core.heapNew_List
      %s.0 : base.Sequence(base.Int) = core.heapGet_List_elems(%l.0)
      %e.0 : base.Int = core.seqSelect[base.Int](%s.0, %x.0)
      ret(%e.0)
  }
  func @heap.dangling(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %c.0 : core.Cell = core.refCell(%x.0)
      %v.0 : base.Int = core.heapGet_Cell_value(%c.0)
      ret(%v.0)
  }
  func @heap.wrong(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %e.0 : core.Value = core.exceptional
      %v.0 : base.Int = core.getInteger_value(%e.0)
      ret(%v.0)
  }
}"

/--
info: 3: returned 4
-5: returned -4
-/
#guard_msgs in
#eval run heap ["heap", "main"] [3, -5]
/-- info: 0: fault Strata.Dyn.Exec.Fault.failure "core.seqSelect: index 0 out of range" -/
#guard_msgs in
#eval run heap ["heap", "fresh"] [0]
/--
info: 0: fault Strata.Dyn.Exec.Fault.failure "core.heapGet_Cell_value: no Cell at address 0"
-/
#guard_msgs in
#eval run heap ["heap", "dangling"] [0]
/--
info: 0: fault Strata.Dyn.Exec.Fault.failure "core.getInteger_value: expected core.integer"
-/
#guard_msgs in
#eval run heap ["heap", "wrong"] [0]

end Strata.Dyn.LowerTest
