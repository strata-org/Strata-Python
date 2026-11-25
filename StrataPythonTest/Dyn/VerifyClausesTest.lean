/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Pipeline
public import StrataDyn.DDMRead
meta import StrataPython.Dyn.Verify.Pipeline
meta import StrataDyn.DDMRead
meta import StrataDyn.Env.WF
meta import StrataDynTest.ScaleTiming

set_option autoImplicit false

/-! # The clause checks, the gap scan and the record check of a verify run, on hand-made modules

Modules read from Dyn text, without Python.
- The deny form: PySpec's region of `assert False` passes; with a second instruction, and with a
  failure block that returns true (which the reader refuses, so the test changes the region it
  read), it fails.
- `clauseKindProblem`: a tagged ensures, a free requires and a clause of a defined function each
  fail, with their messages.
- The gap scan: a `py.unsupported`, an extern function and a stub each give a gap, which the
  translator's stage reports as a refusal when no diagnostic does.
- `readWithoutForm`: a read function of the manifest without a clause form is named.
- `recordFunctions`: each record's function must be an extern function of the generated module, with
  a scale test at `n` and `4n` records and functions. -/

namespace StrataPython.Dyn.VerifyClausesTest

open Strata.Dyn Strata.Dyn.Verify StrataPython.Dyn StrataPython.Dyn.Verify Strata.Dyn.ScaleTiming

/-- The module read from `text` in the Python environment. -/
def readModule (text : String) : IO (Module Py.env Info) := do
  match ← Module.read Py.env text "t.dyn" with
  | .error e => throw (IO.userError (toString e))
  | .ok m => return m

/-- The extern function `@m.f` with one requires, tagged "read-only", whose region is PySpec's region
of `assert False`, with the instructions `extra` after `py.boolLit`. -/
def denyText (extra : String := "") : String := s!"module m \{
  extern func @m.f(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value)
    requires \"read-only: x\" \{
      pre.0():
        %bool.0 : py.Value = py.boolLit(false)
{extra}        %cond.0 : base.Bool = py.truthy(%bool.0) ^fail.0()
        ret(%cond.0)
      fail.0(%e.0 : py.Value):
        ret(false)
    }
}
"

/-- The profile of a `deny` property with the tag "read-only". -/
def profile : Profile :=
  { properties := [{ tag := "no-exception-escapes", id := "no-exception-escapes", shape := .escape },
                   { tag := "read-only", id := "read-only", shape := .deny "aws-reads" none }],
    trusted := [.text "aws-reads" "x"] }

/-- The model module `m` of the generated origin. -/
def modelOf (m : Module Py.env Info) : ModelModule := { name := "m", module := m, origin := .generated }

/-- The one function of `m` and its one requires. -/
def clauseOf (m : Module Py.env Info) : IO (Func Py.env Info × Clause Py.env Info) := do
  match m.raw.funcs.toList with
  | [f] => match f.contract.requires.toList with
    | [c] => return (f, c)
    | _ => throw (IO.userError "not one requires")
  | _ => throw (IO.userError "not one function")

/-- What the deny check says of the modules `ms`. -/
def denyOf (ms : Array ModelModule) : String :=
  match denyCheck profile "read-only" ms with
  | .passed => "passed"
  | .failed o msg => s!"failed {repr o}: {msg}"

/-- `r`, with the constant of each block's first `const` instruction replaced by `c`, from block
`from` on. -/
def withConst (r : Region Py.env Info) (fromBlock : Nat) (c : Const) : Region Py.env Info :=
  { blocks := r.blocks.mapIdx fun i b =>
      if i < fromBlock then b
      else { b with instrs := b.instrs.map fun
        | .const info d _ => .const info d c
        | x => x } }

/--
info: true
false
false
passed
failed Strata.Dyn.Verify.ModuleOrigin.generated: the clause of 'read-only' of m.f in the module 'm' isn't assert False
-/
#guard_msgs in
#eval do
  let good ← readModule (denyText)
  let (_, c) ← clauseOf good
  IO.println (isDenyRegion c.region)
  -- A second instruction before the test.
  let two ← readModule (denyText "        %k.0 : base.Bool = const true\n")
  let (_, c2) ← clauseOf two
  IO.println (isDenyRegion c2.region)
  -- A failure block that returns true: the region is true in a state where the test fails.
  IO.println (isDenyRegion (withConst c.region 1 (.bool true)))
  IO.println (denyOf #[modelOf good])
  IO.println (denyOf #[modelOf two])

-- A tagged clause must be a requires, not free, of an extern function.
/--
info: none
the clause of 'read-only' of m.f in the module 'm' is an ensures, which a call assumes
the clause of 'read-only' of m.f in the module 'm' is free
the clause of 'read-only' of m.f in the module 'm' is on a defined function
-/
#guard_msgs in
#eval do
  let m ← readModule (denyText)
  let (f, c) ← clauseOf m
  let mm := modelOf m
  let text (p : Option String) : String := p.getD "none"
  IO.println (text (clauseKindProblem "read-only" mm f (true, c)))
  IO.println (text (clauseKindProblem "read-only" mm f (false, c)))
  IO.println (text (clauseKindProblem "read-only" mm f (true, { c with free := true })))
  IO.println (text (clauseKindProblem "read-only" mm { f with extern := false } (true, c)))

/-! ## Gaps without a diagnostic -/

/-- A module with the function `body`. -/
def moduleWith (body : String) : String := s!"module m \{\n{body}}\n"

/-- A defined function that computes `py.unsupported`. -/
def unsupportedFn : String :=
  "  func @m.f(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %str.0 : py.Value = py.strLit(\"x\")
      %unsupported.0 : py.Value = py.unsupported(%str.0)
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%unsupported.0)
      ret(%ret.0)
  }
"

/-- A defined function that returns None. -/
def plainFn : String :=
  "  func @m.g(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value) {
    entry.0(%args.0 : py.Value, %kwargs.0 : py.Value):
      %none.0 : py.Value = py.noneLit
      %ret.0 : base.Except(py.Value, py.Value) = base.ok[py.Value, py.Value](%none.0)
      ret(%ret.0)
  }
"

/-- What the translator's stage reports for module `m` when the translator gave no diagnostic. -/
def refusalsOf (m : Module Py.env Info) : List String :=
  (translateStageRefusals #[] m).toList.map fun r => s!"{r.stage} {r.rule.getD "-"}: {r.message}"

/--
info: [translate internal error: the function m.f holds py.unsupported, with no diagnostic]
[translate internal error: the function m.e is extern, with no diagnostic]
[translate internal error: the function m.s is a stub, with no diagnostic]
[]
-/
#guard_msgs in
#eval do
  for body in [unsupportedFn, "  extern func @m.e(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value)\n",
      "  func @m.s() -> base.Unit {\n    entry.0():\n      unreachable\n  }\n", plainFn] do
    IO.println (refusalsOf (← readModule (moduleWith body)))

/-! ## Read functions without a clause form -/

/-- A clause form, whose parameters and region these tests don't read. -/
def aForm : Form := { params := #[], region := { blocks := #[] } }

#guard readWithoutForm [{ function := "r", key := "K" }] [("complete-listings", [("c", aForm), ("r", aForm)])] == none
#guard readWithoutForm [{ function := "r", key := "K" }] [("complete-listings", [("c", aForm)])] == some "r"
-- Forms of another `requires` property count too; without a `requires` property, every read
-- function is named.
#guard readWithoutForm [{ function := "r", key := "K" }, { function := "s", key := "L" }]
  [("a", [("r", aForm)]), ("b", [("s", aForm)])] == none
#guard readWithoutForm [{ function := "r", key := "K" }] [] == some "r"
#guard readWithoutForm [] [] == none

/-! ## Each record's function is an extern function of the generated module -/

/-- The generated module `_pyhard_aws` with the extern functions `f0` to `f{n-1}`. -/
def externsText (n : Nat) : String :=
  "module _pyhard_aws {\n" ++ String.join ((List.range n).map fun i =>
    s!"  extern func @_pyhard_aws.f{i}(%args.0 : py.Value, %kwargs.0 : py.Value) -> base.Except(py.Value, py.Value)\n") ++
  "}\n"

/-- A call record of the function `fn`. -/
def recordOf (i : Nat) (fn : String) : CallRecord := ⟨2 * i, 2 * i + 1, fn, "op", .call⟩

/-- The records of the functions `f0` to `f{n-1}`. -/
def records (n : Nat) : Array CallRecord := ((List.range n).map fun i => recordOf i s!"f{i}").toArray

/-- What `recordFunctions` says: the pairs, or its message. -/
def functionsOf (ms : Array ModelModule) (rs : Array CallRecord) : String :=
  match recordFunctions "_pyhard_aws" ms rs with
  | .ok fs => s!"{fs.toList}"
  | .error e => e

/--
info: [(_pyhard_aws, f0), (_pyhard_aws, f1), (_pyhard_aws, f0)]
the record of 'f2' names no extern function of a generated module
the record of 'f0' names no extern function of a generated module
the record of 'f0' names no extern function of a generated module
-/
#guard_msgs in
#eval do
  let m ← readModule (externsText 2)
  let gen : ModelModule := { name := "_pyhard_aws", module := m, origin := .generated }
  IO.println (functionsOf #[gen] #[recordOf 0 "f0", recordOf 1 "f1", recordOf 2 "f0"])
  IO.println (functionsOf #[gen] #[recordOf 0 "f0", recordOf 1 "f2"])
  -- A task model of the same name, or a generated module of another name, doesn't count.
  IO.println (functionsOf #[{ gen with origin := .task }] #[recordOf 0 "f0"])
  IO.println (functionsOf #[{ gen with name := "other" }] #[recordOf 0 "f0"])

-- Linear in the records and the module's functions: `n` and `4n` of each.
#eval do
  let small ← readModule (externsText 2000)
  let large ← readModule (externsText 8000)
  let input (m : Module Py.env Info) (n : Nat) : Array ModelModule × Array CallRecord :=
    (#[{ name := "_pyhard_aws", module := m, origin := .generated }], records n)
  scalesLinearly "record functions" 2000 (fun _ => (input small 2000, input large 8000))
    fun (ms, rs) => match recordFunctions "_pyhard_aws" ms rs with
      | .ok fs => fs.size == rs.size
      | .error _ => false

end StrataPython.Dyn.VerifyClausesTest
