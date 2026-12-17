/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Inline
public import StrataDyn.DDMRead
meta import StrataPython.Dyn.Inline
meta import StrataDyn.DDMRead
import StrataDyn.Env.WF
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The inlining stage on large modules

The stage's work (the conditions, the splice, the well-formedness check and the un-inlining
check), counted in heartbeats, on a module with `n` and `4n` helpers, all called from one block of
`main`; on one with `n` and `4n` helpers, each called in its own comprehension; and on a module with
one helper of `n` and `4n` blocks, each with its own return.
A stage in linear time does about 4 times the work on the larger input, and one in quadratic time
about 16 times; the test fails at 6 or more. A heartbeat is one allocation, so the count doesn't
depend on the machine. With `DYN_SCALE_TIME=1`, it also times the stage on both inputs, which
covers work that allocates nothing, such as scans of an array.
-/

namespace StrataPython.Dyn.InlineScaleTest

open Strata.Dyn StrataPython.Dyn

/-- The function `@m.NAME`: it binds one argument `a`, runs `body`, and returns at its ends. -/
private def helper (name body : String) : String :=
  s!"  func @m.{name}(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) \{
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %a.0 : py.Value = py.undef(\"a\")
      %defaults.0 : py.Value = py.mkTuple(%a.0)
      %bound.0 : py.Value = py.bindArgs(%args.0, %kwargs.0, %defaults.0, \"{name}\", 0, 1, false, false, \"a\") ^propagate.0()
      %a.1 : py.Value = py.tupleGet(%bound.0, 0)
" ++ body ++ "    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
"

/-- `main`'s calls of the helpers, one after another in its entry block. -/
private def callsInBlock (helpers : List (String × String)) : String :=
  String.join <| helpers.zipIdx.map fun ((h, _), i) =>
    s!"      %h.{i} : py.Value = py.loadGlobal(\"m\", \"{h}\") ^propagate.0()\n" ++
    s!"      %x.{i} : py.Value = py.intLit({i})\n" ++
    s!"      %t.{i} : py.Value = py.mkTuple(%x.{i})\n" ++
    s!"      %k.{i} : py.Value = py.mkKwargs\n" ++
    s!"      %r.{i} : py.Value = py.call(%h.{i}, %t.{i}, %k.{i}) ^propagate.0()\n"

/-- `main`'s calls of the helpers, each in the `each` region of its own list comprehension. -/
private def callsInComps (helpers : List (String × String)) : String :=
  String.join <| helpers.zipIdx.map fun ((h, _), i) =>
    s!"      %xs.{i} : py.Value = py.mkList\n" ++
    s!"      %l.{i} : py.Value = py.listComp(%xs.{i}) ^propagate.0() \{\n" ++
    s!"        each.{i}(%out.{i} : py.ListAcc, %item.{i} : py.Value):\n" ++
    s!"          %h.{i} : py.Value = py.loadGlobal(\"m\", \"{h}\") ^p.{i}()\n" ++
    s!"          %t.{i} : py.Value = py.mkTuple(%item.{i})\n" ++
    s!"          %k.{i} : py.Value = py.mkKwargs\n" ++
    s!"          %r.{i} : py.Value = py.call(%h.{i}, %t.{i}, %k.{i}) ^p.{i}()\n" ++
    s!"          %append.{i} : base.Unit = py.compAppend(%out.{i}) ^p.{i}() \{\n" ++
    s!"            elt.{i}():\n" ++
    s!"              %ok.{i} : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%r.{i})\n" ++
    s!"              ret(%ok.{i})\n" ++
    "          }\n" ++
    s!"          %unit.{i} : base.Unit = base.unit\n" ++
    s!"          %okb.{i} : base.Except(py.Value, base.Unit) = base.ok[py.Value, base.Unit](%unit.{i})\n" ++
    s!"          ret(%okb.{i})\n" ++
    s!"        p.{i}(%e.{i} : py.Value):\n" ++
    s!"          %eb.{i} : base.Except(py.Value, base.Unit) = base.error[py.Value, base.Unit](%e.{i})\n" ++
    s!"          ret(%eb.{i})\n" ++
    "      }\n"

/-- A module whose body defines the helpers `helpers` (name and text), then `main`, and whose
`main` calls each helper once, as `calls` writes the calls. -/
private def moduleWith (helpers : List (String × String))
    (calls : List (String × String) → String := callsInBlock) : String :=
  let defs := String.join <| helpers.zipIdx.map fun ((h, _), i) =>
    s!"      %clo.{i} : py.Value = py.mkClosure[[]](@m.{h}, \"{h}\", \"m\")\n" ++
    s!"      %key.{i} : py.Value = py.strLit(\"{h}\")\n" ++
    s!"      %set.{i} : base.Unit = py.setItem(%globals.0, %key.{i}, %clo.{i}) ^propagate.0()\n"
  let calls := calls helpers
  "module m {
  func @|m.<module>|() -> base.Except(py.Value, py.Value) {
    entry.0():
      %globals.0 : py.Value = py.moduleDict(\"m\")
" ++ defs ++ "      %mclo.0 : py.Value = py.mkClosure[[]](@m.main, \"main\", \"m\")
      %mkey.0 : py.Value = py.strLit(\"main\")
      %mset.0 : base.Unit = py.setItem(%globals.0, %mkey.0, %mclo.0) ^propagate.0()
      %main.0 : py.Value = py.loadGlobal(\"m\", \"main\") ^propagate.0()
      %tuple.0 : py.Value = py.mkTuple
      %kw.0 : py.Value = py.mkKwargs
      %call.0 : py.Value = py.call(%main.0, %tuple.0, %kw.0) ^propagate.0()
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
  func @m.main(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
" ++ calls ++ "      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
    propagate.0(%exc.0 : py.Value):
      %exc.1 : base.Except(py.Value, py.Value) = base.error[py.Value, py.Value](%exc.0)
      ret(%exc.1)
  }
" ++ String.join (helpers.map (·.2)) ++ "}"

/-- `n` helpers that return their argument. -/
private def helpers (n : Nat) : List (String × String) :=
  (List.range n).map fun i =>
    let h := s!"h{i}"
    (h, helper h "      %ok.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%a.1)
      ret(%ok.0)
")

/-- `n` helpers, called in one block. -/
private def many (n : Nat) : String × Nat := (moduleWith (helpers n), n)

/-- `n` helpers, each called in its own comprehension. -/
private def inComps (n : Nat) : String × Nat := (moduleWith (helpers n) callsInComps, n)

/-- One helper of `n` blocks in a chain, each of which may return. -/
private def long (n : Nat) : String × Nat :=
  let blocks := String.join <| (List.range n).map fun i =>
    s!"    b.{i}():\n" ++
    s!"      %c.{i} : base.Bool = py.truthy(%a.1) ^propagate.0()\n" ++
    s!"      branch(%c.{i}) ^r.{i}() ^b.{i + 1}()\n" ++
    s!"    r.{i}():\n" ++
    s!"      %ok.{i} : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%a.1)\n" ++
    s!"      ret(%ok.{i})\n"
  let body := "      jump ^b.0()\n" ++ blocks ++ s!"    b.{n}():\n" ++
    s!"      %ok.{n} : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%a.1)\n" ++
    s!"      ret(%ok.{n})\n"
  (moduleWith [("h", helper "h" body)], 1)

/-- The heartbeats and the milliseconds of the stage on `text`, or why it didn't inline the
expected number of copies. -/
private def workOn (input : String × Nat) : IO (Except String (Nat × Nat)) := do
  let (text, copies) := input
  match ← Module.read Py.env text "t.dyn" with
  | .error e => return .error (toString e)
  | .ok m =>
    let h₀ ← IO.getNumHeartbeats
    let t₀ ← IO.monoMsNow
    let r := Inline.stage m #[]
    let n := match r with
      | .ok _ record => record.copies.size
      | _ => 0
    let h₁ ← IO.getNumHeartbeats
    let t₁ ← IO.monoMsNow
    return if n == copies then .ok (h₁ - h₀, t₁ - t₀)
      else .error (match r with
        | .refused rule _ msg => s!"refused {rule}: {msg}"
        | .internal msg => s!"internal: {msg}"
        | .ok .. => s!"{n} copies")

/-- Whether the work on the input of size `4n` is less than 6 times that on size `n`, in
heartbeats, and with `DYN_SCALE_TIME=1` also in time. -/
private def linear (shape : Nat → String × Nat) (n : Nat) : IO Unit := do
  let timed := (← IO.getEnv "DYN_SCALE_TIME").isSome
  match ← workOn (shape n), ← workOn (shape (4 * n)) with
  | .ok (a, ta), .ok (b, tb) =>
    if b ≥ 6 * a then IO.println s!"not linear: {a} and {b} heartbeats"
    else if timed && tb ≥ 6 * max ta 1 then IO.println s!"not linear: {ta} and {tb} ms"
    else IO.println "linear"
  | .error e, _ | _, .error e => IO.println e

/-- info: linear -/
#guard_msgs in #eval linear many 150

/-- info: linear -/
#guard_msgs in #eval linear inComps 100

/-- info: linear -/
#guard_msgs in #eval linear long 150

end StrataPython.Dyn.InlineScaleTest
