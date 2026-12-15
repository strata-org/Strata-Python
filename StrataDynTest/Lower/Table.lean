/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.Envs
public import StrataDyn.Lower
public import StrataDyn.Core.Table
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The fragment table from `Res` to `CoreRes`

Four operations have fragments of their own: the literal boxes its integer; the comparison
unboxes and compares; the two modulos unbox, compute Python's remainder from the Euclidean one
with a sign correction, and either assert the nonzero fact or branch on it to the exceptional
exit before any result exists.  Everything else, the base's control and `Except` and the
completions' constructors and case, is the default the policy gives (`Lower.Table.ofPolicy`):
the same-shaped operation of the target, types mapped.
-/

namespace Strata.Dyn.LowerTest

-- `let%`.
open Strata.Dyn.Emit

public abbrev S := Res.env
public abbrev C := CoreRes.env

private def unbox (v : Val C CoreRes.Value) : BuildM C Unit (Val C Base.Int) :=
  Build.named "x" (CoreRes.getInteger_value v)

private def box (v : Val C Base.Int) : BuildM C Unit (Val C CoreRes.Value) :=
  Build.named "r" (CoreRes.Value.integer v)

private def constant (n : Int) : BuildM C Unit (Val C Base.Int) := int (.str .base "c") n

/-- `res.intLit`: the integer boxed. -/
public def intLit : Except Fragment.Error (Fragment.Shaped C) :=
  Fragment.sameOp CoreRes.Value.integer.name #[] 1

/-- `res.intNe`: unbox and compare. -/
public def intNe : Except Fragment.Error (Fragment.Shaped C) :=
  Fragment.build [CoreRes.Value, CoreRes.Value] [[Base.Bool]] fun lhs rhs ok => do
    let% ne ← Core.Vocab.ne (← unbox lhs) (← unbox rhs)
    Base.jump (ok.bind ne)

/-- Python's remainder of `x` by `y` from the Euclidean one: shifted by `y` when `y` is negative
and the remainder nonzero.  Delivers the boxed result to `ok`. -/
private def remainder (x y zero : Val C Base.Int) (ok : Target C [CoreRes.Value]) :
    BuildM C Unit Unit := do
  let% m ← Core.Vocab.mod x y
  let% neg ← Core.Vocab.lt y zero
  let% nonexact ← Core.Vocab.ne m zero
  let% fix ← Core.Vocab.boolAnd neg nonexact
  let% shifted ← Core.Vocab.add m y
  let plain ← box m
  let corrected ← box shifted
  Base.branch fix (ok.bind corrected) (ok.bind plain)

/-- `res.intMod`: the nonzero fact is asserted, then the remainder. -/
public def intMod : Except Fragment.Error (Fragment.Shaped C) :=
  Fragment.build [CoreRes.Value, CoreRes.Value] [[CoreRes.Value]] fun lhs rhs ok => do
    let x ← unbox lhs
    let y ← unbox rhs
    let zero ← constant 0
    let% nonzero ← Core.Vocab.ne y zero
    discard <| Lower.assertion .fault nonzero
    remainder x y zero ok

/-- `res.intModMayRaise`: a zero divisor leaves by the exceptional exit with the exceptional
value; otherwise the remainder. -/
public def intModMayRaise : Except Fragment.Error (Fragment.Shaped C) :=
  Fragment.build [CoreRes.Value, CoreRes.Value] [[CoreRes.Value], [CoreRes.Value]]
    fun lhs rhs ok err => do
      let x ← unbox lhs
      let y ← unbox rhs
      let zero ← constant 0
      let% nonzero ← Core.Vocab.ne y zero
      let% exc ← CoreRes.Value.exceptional
      let go ← freshLabel []
      Base.branch nonzero go.goto (err.bind exc)
      let _ ← startBlock go
      remainder x y zero ok

/-- The policy's default table. -/
public def defaults : Lower.Table S C := Lower.Table.ofPolicy S C

/-- The table: the four fragments above, then the defaults. -/
public def table : Lower.Table S C :=
  { defaults with
    insn := fun ls i =>
      match i with
      | .const .. => throw .constant
      | .apply _ _ r _ _ _ _ =>
        if r.name == Res.intLit.name then intLit
        else if r.name == Res.intNe.name then intNe
        else if r.name == Res.intMod.name then intMod
        else if r.name == Res.intModMayRaise.name then intModMayRaise
        else defaults.insn ls i }

end Strata.Dyn.LowerTest
