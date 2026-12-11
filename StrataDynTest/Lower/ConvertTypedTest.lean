/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import all StrataDynTest.Lower.ConvertTest
import all StrataDynTest.Lower.ConvertOpsTest
import all StrataDynTest.Lower.ConvertRefusalTest
meta import all StrataDynTest.Lower.ConvertTest
meta import all StrataDynTest.Lower.ConvertOpsTest
meta import all StrataDynTest.Lower.ConvertRefusalTest
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The conversion writes the program Core's checker returns

The conversion annotates every operator and variable itself (`Convert.Builders`), so Core's checker
returns the program it emits unchanged.  On the toys the conversion tests convert, this runs Core's
checker on the emitted program itself, from Core's factory and the conversion's context, not
through the conversion's own call of it (`Convert.check`), and fails unless the checker accepts the
program and returns it, and the conversion returns that program: the oracle for every annotation,
since a missed instance or variable sort is a declaration the checker changes.
-/

namespace Strata.Dyn.ConvertTypedTest

open Strata.Dyn.ToyCore Strata.Dyn.ConvertTest Strata.Dyn.ConvertOpsTest

/-- Core's checker's output for `program`, under the factory and context the conversion checks
in. -/
def checkerOutput (program : Core.Program) : Except String Core.Program := do
  let tenv ← (Core.Factory.typeCheck Convert.programContext Lambda.TEnv.default).mapError
    fun f => s!"Core's factory does not type check: {f}"
  let (out, _) ← (Core.Program.typeCheck Convert.programContext tenv program).mapError toString
  return out

/-- How many declarations of the program `e` the program `c` changes. -/
def changed (e c : Core.Program) : Nat :=
  ((e.decls.zip c.decls).filter fun (d, d') => decide (d ≠ d')).length +
    (e.decls.length - c.decls.length) + (c.decls.length - e.decls.length)

/-- The toy `text` at the boundary, and the program the conversion emits of it (`definable`
offered as definitions), before Core's checker; or fail, naming the toy `name`. -/
def emitted (name text : String) (definable : List String) :
    IO (Σ _ : Lower.Stage LowerTest.CoreToy.env Info (DemotedUnder Core.keepsRegions),
      Converted Info) := do
  let fail {β : Type} (why : String) : IO β := throw (.userError s!"{name}: {why}")
  let .ok m ← read text | fail "does not read"
  let s ← if h : DemotedUnder Core.keepsRegions m.raw then pure (Lower.Stage.first m h)
    else fail "not demoted"
  match Lower.emitWith s true (offered definable) (fun _ => .empty) (fun _ => .source)
      (.source s) with
  | .ok b => return ⟨s, b⟩
  | .error e => fail s!"does not emit: {e}"

/-- Fail unless the toy `text` converts (`definable` offered as definitions), Core's checker accepts
the program it emits and returns it unchanged, and the conversion returns that program. -/
def oracle (name text : String) (definable : List String) : IO Unit := do
  let fail {β : Type} (why : String) : IO β := throw (.userError s!"{name}: {why}")
  let ⟨s, built⟩ ← emitted name text definable
  let checked ← match checkerOutput built.program with
    | .ok p => pure p
    | .error e => fail s!"Core's checker rejects the emitted program: {e}"
  unless decide (checked = built.program) do
    fail s!"Core's checker changes {changed built.program checked} of its {built.program.decls.length} declarations"
  let converted ← match Lower.toCore s true (offered definable) with
    | .ok c => pure c.program
    | .error e => fail s!"does not convert: {e}"
  unless decide (converted = built.program) do fail "the conversion returns another program"

/-- The toys the conversion tests convert, each with the functions offered as definitions: every
operation's family (`ConvertOpsTest`), state read at a call's entry (`oldState`, `bump`), an empty
sequence and a constant map typed by the site (`heap`, `collections`), a datatype's constructors
(`values`, `choices`), a definition applying another (`twoDefinitions`), binders, free binders
where nothing checks them, a call in a trigger (the twin of `ConvertRefusalTest`'s refused
call in a binder's body), and a checked universal over the strings, alone and with a call in its
trigger. -/
def toys : List (String × String × List String) :=
  [("heap", heap, []), ("frames", frames, []), ("loop nonNegative", loop nonNegative, []),
   ("loop belowTwo", loop belowTwo, []), ("contracts", contracts, []), ("oldState", oldState, []),
   ("quantified", quantified, []), ("definable", definable, ["first"]),
   ("twoDefinitions", twoDefinitions false, ["a", "b"]),
   ("joined", joined, ["clamp"]), ("madeInEntry", madeInEntry, []), ("trusting", trusting, []),
   ("bump arms", bump "arms", []), ("bump before", bump "before", []),
   ("bumpClosed", bumpClosed, []), ("exitChecks false", exitChecks false, []),
   ("exitChecks true", exitChecks true, []), ("twoCalls", twoCalls, []),
   ("clauseNamed", clauseNamed, []), ("unitRead", unitRead, []), ("dead", dead, ["f"]),
   ("picked", picked, []), ("models", models, []),
   ("quantifiedInput", quantifiedInput, []),
   ("integers", integers, []), ("strings", strings, []), ("values", values, []),
   ("checks", checks, []), ("choices", choices, []), ("collections", collections, []),
   ("control", control, []), ("gaps", gaps, []),
   ("free binder value", ConvertRefusalTest.freeValue, []),
   ("free binder in a free ensures",
    ConvertRefusalTest.ensuredBy "core.forallIntFree" (free := true), []),
   ("call in a trigger",
    (ConvertRefusalTest.callsIn "ret(true)\n      } {\n        t.0(%j.0 : base.Int):\n          %b.0 : base.Bool = base.callCode[[base.Int], base.Bool](%y.0, %j.0)\n          ret(%b.0)" false).replace
      "core.forallInt" "core.forallIntTrigger[base.Bool]", ["yes"]),
   ("string binder", ConvertRefusalTest.keyDomain, []),
   ("call in a string trigger", ConvertRefusalTest.keyCalls "ret(true)"
      "%b.1 : base.Bool = base.callCode[[base.String], base.Bool](%y.0, %k.2)\n          ret(%b.1)", ["yes"])]

/-- info: 37 toys: Core's checker returns each emitted program unchanged -/
#guard_msgs in
#eval show IO Unit from do
  let failed ← toys.filterMapM fun (name, text, definable) => do
    try oracle name text definable; return none catch e => return some (toString e)
  unless failed.isEmpty do throw (.userError ("\n".intercalate failed))
  IO.println s!"{toys.length} toys: Core's checker returns each emitted program unchanged"

/-! ## The oracle's negative controls

The oracle is seen to fail: a program with one operator's annotation dropped is one Core's
checker changes, which the conversion's own call of it refuses rather than return the changed
program (`Convert.check`, `internal`), and one whose local is declared at another type than its
value's, one it rejects, which that call reports (`coreRejects`). -/

/-- `xs` with its first element that `f` rewrites rewritten, if one is. -/
def rewriteFirst {β : Type} (f : β → Option β) : List β → Option (List β)
  | [] => none
  | x :: xs => match f x with
    | some y => some (y :: xs)
    | none => (rewriteFirst f xs).map (x :: ·)

/-- `p` with the first command of a procedure's blocks that `f` rewrites rewritten, if one is. -/
def rewriteCmd (f : Core.Command → Option Core.Command) (p : Core.Program) : Option Core.Program :=
  let inBlock (lb : String × Imperative.BasicBlock String Core.Command Core.Expression) :=
    (rewriteFirst f lb.2.cmds).map fun cmds => (lb.1, { lb.2 with cmds })
  let inDecl : Core.Decl → Option Core.Decl
    | .proc proc md => match proc.body with
      | .cfg g o => (rewriteFirst inBlock g.blocks).map fun blocks =>
        .proc { proc with body := .cfg { g with blocks } o } md
      | _ => none
    | _ => none
  (rewriteFirst inDecl p.decls).map fun decls => { p with decls }

/-- `e` without the annotation of the operator it applies, if it applies an annotated one. -/
def unannotated : Core.Expression.Expr → Option Core.Expression.Expr
  | .op m o (some _) => some (.op m o none)
  | .app m f a => (unannotated f).map (.app m · a)
  | _ => none

/-- An `init` of a value, stripped of its operator's annotation or declared at `ty`. -/
def rewriteInit (stripped : Bool) (ty : Core.Expression.Ty) : Core.Command → Option Core.Command
  | .cmd (.init x t (.det e) md) =>
    if stripped then (unannotated e).map fun e => .cmd (.init x t (.det e) md)
    else some (.cmd (.init x ty (.det e) md))
  | _ => none

/--
info: one annotation dropped: Core's checker changes 1 of 1 declarations
one annotation dropped: refused, Core's checker returned a program other than the one emitted
a boolean declared int: refused, the program does not type check
-/
#guard_msgs in
#eval show IO Unit from do
  -- `checks` declares `nn := int.ge(k, 0)`, a boolean.
  let ⟨_, built⟩ ← emitted "checks" checks []
  let some stripped := rewriteCmd (rewriteInit true (.forAll [] .int)) built.program
    | throw (.userError "no annotated operator in an init")
  let .ok checked := checkerOutput stripped | throw (.userError "the stripped program is rejected")
  let n := changed stripped checked
  unless n > 0 do throw (.userError "Core's checker returns the stripped program unchanged")
  IO.println
    s!"one annotation dropped: Core's checker changes {n} of {stripped.decls.length} declarations"
  match Convert.check (nm ["toy"]) { built with program := stripped } with
  | .error { reason := .internal m, .. } => IO.println s!"one annotation dropped: refused, {m}"
  | .error e => throw (.userError s!"refused for another reason: {e}")
  | .ok _ => throw (.userError "the conversion returns the program Core's checker changed")
  let some illTyped := rewriteCmd (rewriteInit false (.forAll [] .int)) built.program
    | throw (.userError "no init")
  match Convert.check (nm ["toy"]) { built with program := illTyped } with
  | .error { reason := .coreRejects _, .. } =>
    IO.println "a boolean declared int: refused, the program does not type check"
  | .error e => throw (.userError s!"refused for another reason: {e}")
  | .ok _ => throw (.userError "Core's checker accepts the ill-typed program")

end Strata.Dyn.ConvertTypedTest
