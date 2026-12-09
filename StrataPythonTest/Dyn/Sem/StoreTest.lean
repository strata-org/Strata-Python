/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataPython.Dyn.Sem.Table
import StrataDyn.DDMRead
import StrataDyn.Exec.Run
import StrataPython.Dyn.Sem.Run
meta import StrataPython.Dyn.Sem.Table
meta import StrataDyn.DDMRead
meta import StrataDyn.Exec.Run
meta import StrataPython.Dyn.Sem.Run

set_option autoImplicit false

/-!
# The store frees nothing

An object stays in the store after the program drops its last reference to it, until the run
ends, so the store grows with the number of objects that a run makes, not with its live data
(docs/PythonToDyn.md §13.6). The test runs `x = []` in a loop of 10 and of 20 iterations: each
list but the last loses its only reference on the next iteration, and the longer run ends with 10
more objects in its store, all of them lists.
-/

namespace StrataPython.Dyn.Sem.StoreTest

open Strata.Dyn Strata.Dyn.Exec StrataPython.Dyn.Sem

/-- A module whose `main` runs `for i in range(n): x = []` and returns `None`. -/
def dropLists (n : Nat) : String := s!"module m \{
  func @m.main() -> py.Value \{
    entry.0():
      %range.0 : py.Value = py.loadGlobal(\"m\", \"range\") ^err.0()
      %n.0 : py.Value = py.intLit({n})
      %args.0 : py.Value = py.mkTuple(%n.0)
      %kwargs.0 : py.Value = py.mkKwargs
      %r.0 : py.Value = py.call(%range.0, %args.0, %kwargs.0) ^err.0()
      %iter.0 : py.Value = py.getIter(%r.0) ^err.0()
      %d.0 : py.Value = py.moduleDict(\"m\")
      %key.0 : py.Value = py.strLit(\"x\")
      jump ^head.0()
    head.0():
      %item.0 : py.Value = py.next(%iter.0) ^stop.0()
      %list.0 : py.Value = py.mkList
      %set.0 : base.Unit = py.setItem(%d.0, %key.0, %list.0) ^err.0()
      jump ^head.0()
    stop.0(%exc.0 : py.Value):
      %done.0 : base.Bool = py.isStopIteration(%exc.0)
      branch(%done.0) ^exit.0() ^err.0(%exc.0)
    exit.0():
      %v.0 : py.Value = py.noneLit
      ret(%v.0)
    err.0(%e.0 : py.Value):
      ret(%e.0)
  }
}"

/-- The number of objects in the store, and the number of lists among them, when `@m.main` of
`text` returns `None`. -/
def storeCounts (text : String) : IO (Nat × Nat) := do
  match ← Module.read Py.env text "t.dyn" with
  | .error e => throw <| .userError s!"read: {e}"
  | .ok m =>
    let o := runModule PySem.model m (.str (.str .base "m") "main") #[] 10000
    match o.result, o.read? Value with
    | .ok _, some .none =>
      let objs := o.snapshot.world.store.objs
      return (objs.size, (objs.filter fun ob => ob.payload matches .list ..).size)
    | _, _ => throw <| .userError "the run did not return None"

-- 10 more iterations leave 10 more objects in the store, and all of them are lists.
/-- info: (10, 10) -/
#guard_msgs in
#eval do
  let (size₁, lists₁) ← storeCounts (dropLists 10)
  let (size₂, lists₂) ← storeCounts (dropLists 20)
  IO.println (size₂ - size₁, lists₂ - lists₁)

end StrataPython.Dyn.Sem.StoreTest
