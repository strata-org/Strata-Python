/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import Strata.Languages.Core.Program
public import Std.Data.HashMap
public import Std.Data.HashSet
import Strata.Transform.CFGLoopElim
import StrataDyn.Lower.Convert.Names

set_option autoImplicit false

/-!
# Which invariant a check of the loop cut is of

A verifier that cuts the loops of a program at their heads' invariants (`CFGLoopElim`) labels each
check it adds by the head and the invariant's position: Strata's prefix
(`CFGLoopElim.cfgLoopElimAssertPrefix`), then `entry_<head>_<i>` on entry and `maintain_<key>_<i>`
at the end of an iteration, the key the head and the latch made unique by numbering, and the checks
of the partial calls in them after them, `assert_<check>_calls_…`.  `cutChecks` reads where each
comes from off the cut itself; `attribution` names it, with what the catalog of the converted
program says of the invariant (`Converted.invariants`, `StrataDyn/Lower/Convert.lean`).  An
attribution, never a premise.
-/

namespace Strata.Dyn.Lower

public section

/-- What a check the loop cut adds is of: the procedure, the head and the invariant's position,
and the check's role; the head as the catalog writes it, and as its procedure reads it (`shown`). -/
structure CutCheck where
  procedure : String
  head : String
  shown : String
  index : Nat
  role : String

/-- The checks the loop cut (`CFGLoopElim.cutLoops`) adds to the procedures of `program`, by
label, read off the cut itself: the check on entry and the assumption after the havoc are in
the block the cut puts before a head, which goes to it, and the check at the end of an
iteration is in the block a latch's edge into the head now goes to.  The labels alone do not
say which head and latch: the cut numbers a latch's key to make it unique, and a label may
hold `_`.  A label of the cut is unique only within its procedure, and a verifier's result does not
say which procedure it is of: each label maps to every check that has it, of the procedures
`verified` holds of. -/
def cutChecks (program : _root_.Core.Program) (verified : String → Bool := fun _ => true) :
    Std.HashMap String (Array CutCheck) := Id.run do
  let assertPrefix := _root_.Core.CFGLoopElim.cfgLoopElimAssertPrefix
  let assumed := _root_.Core.CFGLoopElim.cfgLoopElimAssumePrefix ++ "invariant_"
  let index (label : String) : Nat := ((label.splitOn "_").getLast?.bind String.toNat?).getD 0
  let mut out : Std.HashMap String (Array CutCheck) := {}
  let add (out : Std.HashMap String (Array CutCheck)) (label : String) (c : CutCheck) :=
    out.insert label ((out.getD label #[]).push c)
  for d in program.decls do
    let .proc p _ := d | continue
    unless verified p.header.name.name do continue
    let .cfg g _ := p.body | continue
    let .ok (_, cut) := _root_.Core.CFGLoopElim.cutLoops p.header.name.name g | continue
    -- As the catalog writes them (`Convert.siteText`); a label shown within its procedure.
    let procedure := Strata.Dyn.Convert.siteText p.header.name.name
    let within (l : String) :=
      Strata.Dyn.Convert.siteText (Strata.Dyn.Convert.labelWithin p.header.name.name l)
    let check (head lbl role : String) : CutCheck :=
      { procedure, head := Strata.Dyn.Convert.siteText head, shown := within head
        index := index lbl, role }
    let original : Std.HashSet String := .ofList (g.blocks.map (·.1))
    let targetsOf (l : String) (cfg : _root_.Core.DetCFG) : List String :=
      match cfg.blocks.lookup l with
      | some b => match b.transfer with
        | .condGoto _ t f _ | .nondetGoto t f _ => [t, f]
        | .finish _ => []
      | none => []
    for (l, b) in cut.blocks do
      let labels := b.cmds.filterMap fun
        | .cmd (.assert lbl _ _) | .cmd (.assume lbl _ _) => some lbl
        | _ => none
      if !original.contains l then
        -- The block before a head goes to it.
        if let .condGoto _ head _ _ := b.transfer then
          for lbl in labels do
            if lbl.startsWith s!"{assertPrefix}entry_" then
              out := add out lbl (check head lbl "entry")
            else if lbl.startsWith assumed then
              out := add out lbl (check head lbl "assumed after the havoc")
      else
        -- An edge of a latch now ends in a block of the cut's, which checks the head's
        -- invariants.
        -- A `goto` is a branch whose two arms are one edge.
        for (before, after) in ((targetsOf l g).zip (targetsOf l cut)).eraseDups do
          if before == after || original.contains after then continue
          let some back := cut.blocks.lookup after | continue
          for c in back.cmds do
            let .cmd (.assert lbl _ _) := c | continue
            if lbl.startsWith s!"{assertPrefix}maintain_" then
              out := add out lbl (check before lbl s!"maintained from {within l}")
  return out

/-- The catalog of a converted program's loop invariants, read back from its text
(`Converted.catalogText`): by procedure, head and position, the invariant's label and its
supplier's word.  A line of another shape is not an entry. -/
def Catalog.parse (text : String) : Std.HashMap (String × String × Nat) (String × String) :=
  (text.splitOn "\n").foldl (init := {}) fun acc line =>
    match line.splitOn "\t" with
    | [procedure, head, index, label, supplier] =>
      match index.toNat? with
      | some k => acc.insert (procedure, head, k) (label, supplier)
      | none => acc
    | _ => acc

/-- What the obligation labelled `label` is of, if it is a check
of the loop cut, or of the definedness of one, which precondition elimination labels
`assert_<check>_calls_…` or `assume_<check>_calls_…`: the longest check that so prefixes it.
`catalog` names the invariant at a procedure, head and position: its label and supplier
(`Converted.invariants`).  A label several procedures' checks have is said to be of each, as
ambiguous. -/
def attribution (checks : Std.HashMap String (Array CutCheck))
    (catalog : String × String × Nat → Option (String × String)) (label : String) :
    Option String := do
  let (owners, definedness) ← match checks[label]? with
    | some cs => some (cs, false)
    | none =>
      guard (label.startsWith "assert_" || label.startsWith "assume_")
      let inner := (label.drop 7).toString
      let check ← checks.fold (init := none) fun best l _ =>
        if inner.startsWith s!"{l}_calls_" && (best.all (·.length < l.length)) then some l
        else best
      pure ((← checks[check]?), true)
  let describe (check : CutCheck) : String :=
    let what := match catalog (check.procedure, check.head, check.index) with
      | some (invariant, supplier) => s!"{invariant} ({supplier})"
      | none => s!"invariant {check.index}"
    let role := if definedness then s!"definedness of the {check.role} check" else check.role
    s!"{role} of {what} at {check.procedure} {check.shown}"
  match owners.toList with
  | [check] => return describe check
  | owners => return s!"ambiguous, one of: {"; ".intercalate (owners.map describe)}"

end

end Strata.Dyn.Lower
