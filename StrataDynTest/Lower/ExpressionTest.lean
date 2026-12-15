/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDynTest.Lower.Envs
import StrataDyn.Lower.Expression
meta import StrataDynTest.Lower.Envs
meta import StrataDynTest.Lower.ToyEnv
meta import StrataDyn.Lower.Expression
meta import StrataDyn.DDMRead
meta import StrataDyn.DDM
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-! # Regions that read as one expression

`StrataDyn/Lower/Expression.lean` over `CoreRes`: which functions read as one expression
(`pureExpression`), refusals beside the accepted twin (a choice, a cell, an assumption that
restates nothing, a binder's region), the blocks a normal run may return from
(`normalBlocks`), the normal value of a function whose returns are `base.ok` (`normalReturn`),
printed, and the refusal of one that may return an error, a region lifted to a function of its
parameters (`Region.lift`), refused where it reads a value of its function but accepted when
it reads a global of `CoreToy` at the binder, and the instructions
whose results nothing uses dropped (`dropUnusedIn`), at any depth and until none is left. -/

namespace Strata.Dyn.ExpressionTest

open Strata.Dyn.LowerTest

/-- The selected labels in the order of the function, rather than the hash set. -/
private meta def labelsOf (fn : Func CoreRes.env Info) (selected : Std.HashSet Label) :=
  (fn.blocks.filter (selected.contains ·.label)).toList.map (·.label.name.escaped.drop 1)

private meta def module := "module e {
  func @pure(%a.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value):
      %i.0 : base.Bool = core.isInteger(%a.0)
      %d.0 : base.Unit = core.assumeDowncast(%i.0)
      %f.0 : base.Unit = core.assertFault(%i.0)
      %u.0 : base.Unit = core.assumeFact(%i.0)
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.0)
      ret(%ok.0)
  }
  func @choice(%a.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value):
      %n.0 : base.Int = core.chooseInt
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.0)
      ret(%ok.0)
  }
  func @cell(%a.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value):
      %c.0 : base.Ref(core.Value) = base.refNew[core.Value](%a.0)
      %v.0 : core.Value = base.refGet[core.Value](%c.0)
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%v.0)
      ret(%ok.0)
  }
  func @assumes(%a.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value):
      %i.0 : base.Bool = core.isInteger(%a.0)
      %u.0 : base.Unit = core.assumeLowering(%i.0)
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.0)
      ret(%ok.0)
  }
  func @raises(%a.0 : core.Value) -> base.Except(core.Value, core.Value) {
    entry.0(%a.0 : core.Value):
      %i.0 : base.Bool = core.isInteger(%a.0)
      branch(%i.0) ^yes.0() ^no.0()
    yes.0():
      %ok.0 : base.Except(core.Value, core.Value) = base.ok[core.Value, core.Value](%a.0)
      ret(%ok.0)
    no.0():
      %e.0 : base.Except(core.Value, core.Value) = base.error[core.Value, core.Value](%a.0)
      ret(%e.0)
  }
  func @quantified(%n.0 : base.Int) -> base.Bool {
    entry.0(%n.0 : base.Int):
      %all.0 : base.Bool = core.forallInt {
        body.0(%i.0 : base.Int):
          %lt.0 : base.Bool = core.lt(%i.0, %n.0)
          ret(%lt.0)
      }
      ret(%all.0)
  }
}"

/-- Lift the predicate of the quantifier at entry, with its bound index as its only parameter. -/
private meta def liftedPredicate {env : Env Unit} [base ≼ env] (q : Func env Info) :
    IO (Option (Func env Info)) := do
  let some all := q.blocks[0]?.bind (·.instrs[0]?) | throw (.userError "no binder")
  let some body := all.regions[0]? | throw (.userError "no region")
  let some i := body.blocks[0]?.bind (·.params[0]?) | throw (.userError "no index")
  return body.lift (.str .base "lifted") #[i] Base.Bool q.names

/--
info: pure: pure true, normal blocks [entry#0], normal value
module pure {
  func @pure(%a.0 : core.Value) -> core.Value {
    entry.0(%a.0 : core.Value):
      %i.0 : base.Bool = core.isInteger(%a.0)
      %d.0 : base.Unit = core.assumeDowncast(%i.0)
      %f.0 : base.Unit = core.assertFault(%i.0)
      %u.0 : base.Unit = core.assumeFact(%i.0)
      ret(%a.0)
  }
}

choice: pure false, normal blocks [entry#0], normal value
module choice {
  func @choice(%a.0 : core.Value) -> core.Value {
    entry.0(%a.0 : core.Value):
      %n.0 : base.Int = core.chooseInt
      ret(%a.0)
  }
}

cell: pure false, normal blocks [entry#0], normal value
module cell {
  func @cell(%a.0 : core.Value) -> core.Value {
    entry.0(%a.0 : core.Value):
      %c.0 : base.Ref(core.Value) = base.refNew[core.Value](%a.0)
      %v.0 : core.Value = base.refGet[core.Value](%c.0)
      ret(%v.0)
  }
}

assumes: pure false, normal blocks [entry#0], normal value
module assumes {
  func @assumes(%a.0 : core.Value) -> core.Value {
    entry.0(%a.0 : core.Value):
      %i.0 : base.Bool = core.isInteger(%a.0)
      %u.0 : base.Unit = core.assumeLowering(%i.0)
      ret(%a.0)
  }
}

raises: pure true, normal blocks [entry#0, yes#0], normal value none
quantified: pure false, normal blocks [entry#0], normal value none
a region that reads its function's value lifts: false; one that reads its own: true
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← Module.read CoreRes.env module "e.dyn" | throw (.userError "does not read")
  for fn in m.raw.funcs do
    let normal := Lower.normalBlocks fn
    let labels := labelsOf fn normal
    let value := match Lower.normalReturn fn CoreRes.Value with
      | some v => s!"\n{Func.format .full v}"
      | none => " none"
    IO.println s!"{fn.name.escaped.drop 1}: pure {Lower.pureExpression fn}, normal blocks {labels}, \
      normal value{value}"
  let some q := m.raw.funcs.find? (·.name == .str .base "quantified") | throw (.userError "no q")
  let some p := m.raw.funcs[0]? | throw (.userError "no pure")
  let own : Region CoreRes.env _ := ⟨p.blocks⟩
  IO.println s!"a region that reads its function's value lifts: \
    {(← liftedPredicate q).isSome}; one that reads its own: \
    {(own.lift (.str .base "p") p.params p.retType p.names).isSome}"

-- The bound index is the lifted function's only parameter; its expression still reads count.
/--
info: expression: true
module lifted {
  func @lifted(%j.0 : base.Int) -> base.Bool {
    body.1(%j.0 : base.Int):
      %k.1 : base.Int = core.varGet_count
      %p.1 : base.Bool = core.lt(%j.0, %k.1)
      ret(%p.1)
  }
}
-/
#guard_msgs in
#eval show IO Unit from do
  let m ← IO.ofExcept ((← Module.read CoreToy.env "module e {
    func @q() -> base.Bool {
      entry.0():
        %all.0 : base.Bool = core.forallInt {
          body.1(%j.0 : base.Int):
            %k.1 : base.Int = core.varGet_count
            %p.1 : base.Bool = core.lt(%j.0, %k.1)
            ret(%p.1)
        }
        ret(%all.0)
    }
  }" "e.dyn").mapError toString)
  let some q := m.raw.funcs[0]? | throw (.userError "no quantifier function")
  let some f ← liftedPredicate q | throw (.userError "predicate captures an SSA value")
  IO.println s!"expression: {Lower.pureExpression f}\n{Func.format .full f}"

/-- Branch straight out on the left and through a jump on the right. The entry chooses an
integer when `choice`; its arm returns `ok` unless `raises`, and the jump returns an error
when `choice`. -/
private meta def armReturn (choice raises : Bool) :=
  let pick := if choice then "      %n.0 : base.Int = core.chooseInt\n" else ""
  let arm := if raises then "error" else "ok"
  let other := if choice then "error" else "ok"
  s!"module e \{
  func @f(%a.0 : core.Value) -> base.Except(core.Value, core.Value) \{
    entry.0(%a.0 : core.Value):
      %i.0 : base.Bool = core.isInteger(%a.0)
{pick}      %x.0 : base.Except(core.Value, core.Value) = base.{arm}[core.Value, core.Value](%a.0)
      branch(%i.0) ^_(%x.0) ^other.0()
    other.0():
      %y.0 : base.Except(core.Value, core.Value) = base.{other}[core.Value, core.Value](%a.0)
      ret(%y.0)
  }
}"

/--
info: normal [entry#0], pure on normal false, normal return none
normal [entry#0, other#0], pure on normal true, normal return none
normal [], pure on normal true, normal return none
-/
#guard_msgs in
#eval show IO Unit from do
  for (choice, raises) in [(true, false), (false, false), (true, true)] do
    let m ← IO.ofExcept ((← Module.read CoreRes.env (armReturn choice raises) "arm.dyn").mapError toString)
    let some fn := m.raw.funcs[0]? | throw (.userError "no function")
    let normal := Lower.normalBlocks fn
    let labels := labelsOf fn normal
    let value := match Lower.normalReturn fn CoreRes.Value with
      | none => "none"
      | some v => if ({ m.raw with funcs := #[v] } : Module.Raw CoreRes.env _).check.isOk then
          "well formed" else "ill formed"
    IO.println s!"normal {labels}, pure on normal {Lower.pureExpressionOn normal.contains fn}, \
      normal return {value}"

/-- A function with instructions whose results nothing uses: a test and its negation, a literal,
and a test in a binder's region.  The binder, which owns a region, and the test it returns
stay. -/
private meta def unused := "module u {
  func @unused(%a.0 : core.Value) -> base.Bool {
    entry.0(%a.0 : core.Value):
      %i.0 : base.Bool = core.isInteger(%a.0)
      %j.0 : base.Bool = core.isInteger(%a.0)
      %k.0 : base.Bool = core.boolNot(%j.0)
      %n.0 : base.Int = const 3
      %all.0 : base.Bool = core.forallInt {
        body.0(%x.0 : base.Int):
          %u.0 : base.Bool = core.isInteger(%a.0)
          %t.0 : base.Bool = const true
          ret(%t.0)
      }
      ret(%i.0)
  }
}"

/--
info: module unused {
  func @unused(%a.0 : core.Value) -> base.Bool {
    entry.0(%a.0 : core.Value):
      %i.0 : base.Bool = core.isInteger(%a.0)
      %all.0 : base.Bool = core.forallInt {
        body.0(%x.0 : base.Int):
          %t.0 : base.Bool = const true
          ret(%t.0)
      }
      ret(%i.0)
  }
}

module unused {
  func @unused(%a.0 : core.Value) -> base.Bool {
    entry.0(%a.0 : core.Value):
      %i.0 : base.Bool = core.isInteger(%a.0)
      %j.0 : base.Bool = core.isInteger(%a.0)
      %k.0 : base.Bool = core.boolNot(%j.0)
      %all.0 : base.Bool = core.forallInt {
        body.0(%x.0 : base.Int):
          %u.0 : base.Bool = core.isInteger(%a.0)
          %t.0 : base.Bool = const true
          ret(%t.0)
      }
      ret(%i.0)
  }
}
-/
#guard_msgs in
#eval show IO Unit from do
  let .ok m ← Module.read CoreRes.env unused "u.dyn" | throw (.userError "does not read")
  let some fn := m.raw.funcs[0]? | throw (.userError "no function")
  let tests : List Name := ["isInteger", "boolNot"].map (.str (.str .base "core") ·)
  IO.println (Func.format .full (Lower.dropUnusedIn (tests.contains ·) fn))
  IO.println (Func.format .full (Lower.dropUnusedIn (fun _ => false) fn))

end Strata.Dyn.ExpressionTest
