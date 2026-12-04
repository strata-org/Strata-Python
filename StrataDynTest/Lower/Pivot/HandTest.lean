/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.ToyCore
meta import StrataDynTest.Lower.ToyCore
meta import all StrataDyn.Lower.Convert
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# A pivot written by hand

The pivot of `dist`, the distance of two integers, is written here by hand: its locals, its
clause scope, its three blocks, their commands and their exits.  It agrees with the module it
projects to:

* the match accepts it against the module the reader reads (`Pivot.matchProgram`);
* it is the pivot the elaboration makes of that module;
* its fold is the program the conversion returns (`Lower.toCore`), which Core's interpreter runs
  as Dyn's engine runs the module.

So the pivot is data a test can write, and what the match accepts is what the conversion folds.
-/

namespace Strata.Dyn.PivotHandTest

open Strata.Dyn.ToyCore Strata.Dyn.LowerTest Strata.Dyn.Pivot

local notation "E" => CoreToy.env

meta def dist := "module toy {
  func @toy.dist(%a.0 : base.Int, %b.0 : base.Int) -> base.Int {
    entry.0(%a.0 : base.Int, %b.0 : base.Int):
      %d.0 : base.Int = core.sub(%a.0, %b.0)
      %c.0 : base.Bool = core.lt(%a.0, %b.0)
      branch(%c.0) ^neg.0() ^pos.0()
    neg.0():
      %n.0 : base.Int = core.sub(%b.0, %a.0)
      ret(%n.0)
    pos.0():
      ret(%d.0)
  }
}"

/-- The label printed `stem.k`. -/
meta def lbl (stem : String) (k : Nat) : Label := ⟨.num (.str .base stem) k⟩

/-- The pivot of `dist`, by hand, given the module's value of each name it prints. -/
meta def hand (v : String → ValId) : Pivot.Proc E :=
  let Λ : Pivot.Scope := [⟨.value (v "a.0"), .int⟩, ⟨.value (v "b.0"), .int⟩,
    ⟨.value (v "d.0"), .int⟩, ⟨.value (v "c.0"), .bool⟩, ⟨.value (v "n.0"), .int⟩]
  let Ω : Pivot.Scope := [⟨.value (v "a.0"), .int⟩, ⟨.value (v "b.0"), .int⟩, ⟨.result, .int⟩]
  have hΛ : Λ.length = 5 := rfl
  let a : Fin Λ.length := ⟨0, by omega⟩
  let b : Fin Λ.length := ⟨1, by omega⟩
  let d : Fin Λ.length := ⟨2, by omega⟩
  let c : Fin Λ.length := ⟨3, by omega⟩
  let n : Fin Λ.length := ⟨4, by omega⟩
  let entry : Pivot.PBlock E Λ 3 :=
    { label := lbl "entry" 0, heads := #[]
      cmds := #[.op 0 d (Convert.Prim.sub).name (.prim .sub) #v[a, b],
                .op 1 c (Convert.Prim.lt).name (.prim .lt) #v[a, b]]
      term := .branch c 1 2 }
  let neg : Pivot.PBlock E Λ 3 :=
    { label := lbl "neg" 0, heads := #[]
      cmds := #[.op 0 n (Convert.Prim.sub).name (.prim .sub) #v[b, a]]
      term := .ret n }
  let pos : Pivot.PBlock E Λ 3 := { label := lbl "pos" 0, heads := #[], cmds := #[], term := .ret d }
  { name := .str (.str .base "toy") "dist", Λ, Ω, requires := #[], ensures := #[], n := 3
    blocks := #v[entry, neg, pos] }

/-- The job of `dist`, the checks' context, the elaborated pivot, and the module. -/
meta def job : IO (Pivot.Job E Info × Pivot.Checked E Info × Pivot.Program E × Module CoreToy.env Info) := do
  let m ← match ← read dist with
    | .ok m => pure m
    | .error e => throw (.userError s!"does not read: {e}")
  let some s := if h : DemotedUnder Core.keepsRegions m.raw then some (Lower.Stage.first m h) else none
    | throw (.userError "not demoted")
  let .ok b := Lower.boundary s | throw (.userError "not at the boundary")
  let q : Pivot.Job E Info :=
    { stage := b, onlyUsedTypes := true, definable := fun _ => false,
      origin := fun _ => .empty, supplier := fun _ => .source }
  let .ok C := checks q | throw (.userError "the checks refuse it")
  let .ok P := elabProgram q C | throw (.userError "it does not elaborate")
  return (q, C, P, m)

/--
info: the match accepts the hand-written pivot
it is the elaborated pivot: the same locals, clause scope, labels, commands and exits
its fold is the conversion's program
dist(3, 5): dyn returned 2, core returned 2
dist(5, 3): dyn returned 2, core returned 2
dist(int.neg(4), 4): dyn returned 8, core returned 8
-/
#guard_msgs in
#eval show IO Unit from do
  let (q, C, P, m) ← job
  let some fn := m.raw.funcs[0]? | throw (.userError "no function")
  let v (s : String) : ValId := ⟨(fn.names.findIdx? (· == valueNamed s)).getD 0⟩
  let p := hand v
  let H : Pivot.Program E := { defs := #[], procs := #[p] }
  unless matchProgram q C H matches .ok () do
    throw (.userError s!"the match refuses it: {match matchProgram q C H with | .error e => toString e | .ok _ => ""}")
  IO.println "the match accepts the hand-written pivot"
  let some e := P.procs[0]? | throw (.userError "no elaborated procedure")
  unless e.name == p.name && e.Λ == p.Λ && e.Ω == p.Ω && e.n == p.n do
    throw (.userError "the elaboration makes another procedure")
  let cmd {Λ : Pivot.Scope} : Pivot.Cmd E Λ → String
    | .lit pos v _ => s!"lit {pos} {v.id}"
    | .skip pos => s!"skip {pos}"
    | .op pos dst name _ site =>
      s!"op {pos} {dst.val} {name.escaped} {(Convert.Sig.Args.operands site).map (·.val)}"
    | .quant pos dst name free index .. => s!"quant {pos} {dst.val} {name.escaped} {free} {index.id}"
  let shape (q : Pivot.Proc E) : List (String × List String × String) := q.blocks.toList.map fun bk =>
    (bk.label.name.escaped, bk.cmds.toList.map cmd, match bk.term with
      | .ret x => s!"ret {x.val}" | .goto i => s!"goto {i.val}"
      | .branch x i j => s!"branch {x.val} {i.val} {j.val}" | .unreachable => "unreachable")
  unless shape e == shape p do throw (.userError s!"other blocks: {shape e}, by hand {shape p}")
  IO.println "it is the elaborated pivot: the same locals, clause scope, labels, commands and exits"
  let .ok folded := fold q C H | throw (.userError "the fold refuses it")
  let .ok converted := toCore m | throw (.userError "the conversion refuses it")
  unless toString folded.program == toString converted.program do
    throw (.userError "the fold differs from the conversion")
  IO.println "its fold is the conversion's program"
  for inputs in [#[Input.int 3, .int 5], #[.int 5, .int 3], #[.int (-4), .int 4]] do
    runBoth m folded "dist" inputs

end Strata.Dyn.PivotHandTest
