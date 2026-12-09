/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.CompEffects
public import StrataDyn.DDMRead
meta import StrataPython.Dyn.CompEffects
meta import StrataDyn.DDMRead
import StrataDyn.Env.WF
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The comprehension-effects check on large comprehensions

The check's work, counted in heartbeats, on a comprehension whose region has `n` and `4n` blocks,
each pushing and popping a handler; on one whose block has `n` and `4n` pairs of instructions; and
on `n` and `4n` comprehensions over the end of a chain of as many `py.requireDefined`, whose sources
the check follows back.
A check in linear time does about 4 times the work on the larger input, and one in quadratic time
about 16 times; the test fails at 6 or more. A heartbeat is one allocation, so the count doesn't
depend on the machine.
-/

namespace StrataPython.Dyn.CompEffectsScaleTest

open Strata.Dyn StrataPython.Dyn

/-- A module whose comprehension's `each` region runs `body`, then adds the item. -/
private def moduleWith (body : String) : String :=
  "module m {
  func @|m.<module>|() -> base.Except(py.Value, py.Value) {
    entry.0():
      %d.0 : py.Value = py.moduleDict(\"m\")
      %clo.0 : py.Value = py.mkClosure[[]](@m.main, \"main\", \"m\")
      %key.0 : py.Value = py.strLit(\"main\")
      %set.0 : base.Unit = py.setItem(%d.0, %key.0, %clo.0) ^propagate.0()
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
  func @m.main(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %xs.0 : py.Value = py.mkList
      %list.0 : py.Value = py.listComp(%xs.0) ^propagate.0() {
        each.0(%out.0 : py.ListAcc, %item.0 : py.Value):
" ++ body ++ "          %append.0 : base.Unit = py.compAppend(%out.0) ^propagate.1() {
            elt.0():
              %ok.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%item.0)
              ret(%ok.0)
          }
          %unit.0 : base.Unit = base.unit
          %ok.1 : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%unit.0)
          ret(%ok.1)
        propagate.1(%exc.4 : py.Value):
          %exc.5 : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%exc.4)
          ret(%exc.5)
      }
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
}"

/-- `n` pairs of a push and its pop in one block. -/
private def pairs (n : Nat) : String :=
  String.join <| (List.range n).map fun i =>
    s!"          %prev.{i} : py.Value = py.pushExcInfo(%item.0)\n" ++
    s!"          %pop.{i} : base.Unit = py.popExcept(%prev.{i})\n"

/-- `n` blocks in a chain, each pushing and popping, before the block that adds the item. -/
private def chain (n : Nat) : String :=
  "          jump ^b.0()\n" ++ String.join ((List.range n).map fun i =>
    s!"        b.{i}():\n" ++
    s!"          %prev.{i} : py.Value = py.pushExcInfo(%item.0)\n" ++
    s!"          %pop.{i} : base.Unit = py.popExcept(%prev.{i})\n" ++
    s!"          jump ^b.{i + 1}()\n") ++ s!"        b.{n}():\n"

/-- A module whose `main` makes a chain of `n` reads of one list, then `n` comprehensions over the
chain's end. -/
private def sources (n : Nat) : String :=
  let chain := String.join <| (List.range n).map fun i =>
    s!"      %x.{i + 1} : py.Value = py.requireDefined(%x.{i}, \"x\", \"NameError\", \"m\") ^propagate.0()\n"
  let comps := String.join <| (List.range n).map fun j =>
    s!"      %l.{j} : py.Value = py.listComp(%x.{n}) ^propagate.0() \{\n" ++
    s!"        each.{j}(%out.{j} : py.ListAcc, %item.{j} : py.Value):\n" ++
    s!"          %append.{j} : base.Unit = py.compAppend(%out.{j}) ^p.{j}() \{\n" ++
    s!"            elt.{j}():\n" ++
    s!"              %ok.{j} : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%item.{j})\n" ++
    s!"              ret(%ok.{j})\n" ++
    "          }\n" ++
    s!"          %unit.{j} : base.Unit = base.unit\n" ++
    s!"          %okb.{j} : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%unit.{j})\n" ++
    s!"          ret(%okb.{j})\n" ++
    s!"        p.{j}(%e.{j} : py.Value):\n" ++
    s!"          %eb.{j} : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%e.{j})\n" ++
    s!"          ret(%eb.{j})\n" ++
    "      }\n"
  "module m {
  func @|m.<module>|() -> base.Except(py.Value, py.Value) {
    entry.0():
      %d.0 : py.Value = py.moduleDict(\"m\")
      %clo.0 : py.Value = py.mkClosure[[]](@m.main, \"main\", \"m\")
      %key.0 : py.Value = py.strLit(\"main\")
      %set.0 : base.Unit = py.setItem(%d.0, %key.0, %clo.0) ^propagate.0()
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
  func @m.main(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %x.0 : py.Value = py.mkList
" ++ chain ++ comps ++ "      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
}"

/-- The heartbeats of the check on `text`, or why it didn't run; `comps` comprehensions expected. -/
private def workOn (text : String) (comps : Nat) : IO (Except String Nat) := do
  match ← Module.read Py.env text "t.dyn" with
  | .error e => return .error (toString e)
  | .ok m =>
    let h₀ ← IO.getNumHeartbeats
    let r := CompEffects.check m [] []
    let n := match r with | .ok c => c.comprehensions | .error _ => 0
    let h₁ ← IO.getNumHeartbeats
    return if n == comps then .ok (h₁ - h₀) else .error "the check refused the module"

/-- The heartbeats of the check on the module with `body`. -/
private def work (body : String) : IO (Except String Nat) := workOn (moduleWith body) 1

/-- Whether the work on the input of size `4n` is less than 6 times that on size `n`. -/
private def linear (shape : Nat → String) (n : Nat) : IO Unit := do
  match ← work (shape n), ← work (shape (4 * n)) with
  | .ok a, .ok b => IO.println (if b < 6 * a then "linear" else s!"not linear: {a} and {b}")
  | .error e, _ | _, .error e => IO.println e

/-- Whether the work on `sources (4n)` is less than 6 times that on `sources n`. -/
private def linearSources (n : Nat) : IO Unit := do
  match ← workOn (sources n) n, ← workOn (sources (4 * n)) (4 * n) with
  | .ok a, .ok b => IO.println (if b < 6 * a then "linear" else s!"not linear: {a} and {b}")
  | .error e, _ | _, .error e => IO.println e

/-- info: linear -/
#guard_msgs in #eval linear pairs 250

/-- info: linear -/
#guard_msgs in #eval linear chain 250

/-- info: linear -/
#guard_msgs in #eval linearSources 100

end StrataPython.Dyn.CompEffectsScaleTest
