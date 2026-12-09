/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Concrete
-- The links below are changed by compiled code.
meta import StrataPython.Dyn.Sem.Concrete
meta import StrataDynTest.ScaleTiming

set_option autoImplicit false

/-!
# The cost of a class's subclass links

A class keeps the classes that have it as a base in the array `ClassObj.subclasses`.
`Prim.classRelink` changes it with `Prim.withLink`, through `ObjStore.update`: a new link goes at
the array's end, and a link is removed after a scan that finds it.  These tests make the same
changes on one class with `n` and with `4n` links: they add the links one by one, and they move the
last link out and back again 20 times.  Both take time linear in the number of links when each
change is made in place.  A copy of the array at each added link would make the first test take
quadratic time: in our runs, such a copy made 50,000 links take 14 times as long as 12,500.  With
`DYN_SCALE_TIME=1`, `scalesLinearly` (`StrataDynTest/ScaleTiming.lean`) fails when the larger
input takes 8 times as long as the smaller one, or longer: run the tests as
`DYN_SCALE_TIME=1 lake lean StrataPythonTest/Dyn/Sem/LinkScaleTest.lean`.  Without it, they only
check the links that the changes give, so a busy build host can't make them fail.
-/

namespace StrataPython.Dyn.Sem.LinkScaleTest

open Strata.Dyn.ScaleTiming Strata.Dyn.Exec

/-- A class with no bases and no links. -/
def classA : ClassObj :=
  { name := "A", qualname := "A", «module» := "m", bases := #[], mro := .c3 #[], ns := 0,
    base := .builtin .object, solidBase := .builtin .object }

/-- A store with one object, the class `classA`, as object 0. -/
def oneClass : ObjStore Run := { objs := #[{ cls := .builtin .type, payload := .cls classA }] }

/-- The store with the class `c` added to object 0's links, or removed from them. -/
def link (st : ObjStore Run) (c : Value) (add : Bool) : ObjStore Run :=
  st.update 0 fun o => { o with payload := Prim.withLink c add o.payload }

/-- Object 0's links. -/
def links (st : ObjStore Run) : Array Value :=
  match st.get? 0 with
  | some { payload := .cls k, .. } => k.subclasses
  | _ => #[]

/-- Object 0 with the links `obj 1` to `obj m`, added in that order. -/
def linked (m : Nat) : ObjStore Run := m.fold (fun i _ st => link st (.obj (i + 1)) true) oneClass

/-- `linked m` after its last link is moved out and back `w` times. -/
def moved (m w : Nat) : ObjStore Run :=
  w.fold (fun _ _ st => link (link st (.obj m) false) (.obj m) true) (linked m)

-- A link goes at the end, a removed one leaves the others in their order, and a class linked
-- again goes to the end.
#guard links (link (linked 3) (.obj 2) false) == #[.obj 1, .obj 3]
#guard links (link (link (linked 3) (.obj 1) false) (.obj 1) true) == #[.obj 2, .obj 3, .obj 1]
#guard links (moved 3 2) == #[.obj 1, .obj 2, .obj 3]

#eval scalesLinearly "adding links" 25000 (fourfold id) fun m =>
  let ks := links (linked m)
  ks.size == m && ks.back? == some (.obj m)

#eval scalesLinearly "moving the last link out and back 20 times" 12500 (fourfold id) fun m =>
  let ks := links (moved m 20)
  ks.size == m && ks.back? == some (.obj m)

end StrataPython.Dyn.Sem.LinkScaleTest
