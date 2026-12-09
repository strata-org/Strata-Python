/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDyn.DSL
public import StrataDyn.Core.Env
public import StrataDyn.Base
public import StrataDyn.Exec
public import StrataDyn.Exec.Base
import StrataDyn.Core.Table
import StrataDyn.DDMRead
import StrataDyn.Exec.Run
meta import StrataDyn.Core.Table
meta import StrataDyn.DDMRead
meta import StrataDyn.Exec.Run
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The policy's table passes on only what source and target share

A source that declares its own operation under a name the target's vocabulary also has,
`core.add`, here a subtraction, is not the target's `core.add`: the policy's table does not
cover it, as it covers no operation it has no fragment for; the same operation under a name the
target lacks is refused the same way.

Types follow the generator's one rule (`Core.Policy.headOf`): a source primitive spelt as the
target's object type, `core.Cell`, represented by an integer, maps to the integer, as the field
of the source datatype holding one does, not to the object type's reference that the target
declares under that name; and so does one spelt as an instruction of the vocabulary,
`core.add`, which is no type of it.

A case over a target generated for another source is refused unless the image declares the
source's constructors in the source's order.
-/

namespace Strata.Dyn.TableOverlapTest

open Exec

/-- A source with its own `core.add`, a subtraction, and the same under another name; and a
datatype, so that the target declares something of its own. -/
public environment Source extends Base where
  namespace core
  open base
  pure insn add (left right : Int) : Int
  pure insn other (left right : Int) : Int
  data Tag where
    | tag
  end core

#dyn_types Source

@[expose, dyn_sem Source.add] public def sourceAdd (left right : Int) : Int := left - right
@[expose, dyn_sem Source.other] public def sourceOther (left right : Int) : Int := left - right

#dyn_coverage Source (complete)

/-- A policy that represents nothing. -/
public def policy : Core.Policy := { primitives := #[] }

public section

#dyn_core_env Target for Source (policy := policy)

end

/-- Lower `op(6, 2)` by the policy's table. -/
private def lowered (op : String) : IO Unit := do
  let text := "module overlap {
  func @f() -> base.Int {
    entry.0():
      %r.0 : base.Int = " ++ op ++ "(6, 2)
      ret(%r.0)
  }
}"
  match ← Module.read Source.env text "overlap.dyn" with
  | .error e => IO.println e
  | .ok m =>
    match lower (Lower.Table.ofPolicy Source.env Target.env) (Lower.Stage.of m) with
    | .error e => IO.println e
    | .ok _ => IO.println s!"{op}: lowers"

/--
info: .f:.entry#0:2: the table has no fragment of .core.add: .core.add is not covered
.f:.entry#0:2: the table has no fragment of .core.other: .core.other is not covered
-/
#guard_msgs in
#eval do
  lowered "core.add"
  lowered "core.other"

/-- A source with a primitive spelt as the target's object type, one spelt as an instruction of
the vocabulary, and a datatype holding the first. -/
public environment Spelt extends Base where
  namespace core
  type Cell
  type add
  data Box where
    | box (c : Cell)
  end core

/-- A source cell: an integer. -/
public structure SpeltCell where
  n : Int

/-- A source `add`: an integer. -/
public structure SpeltAdd where
  n : Int

attribute [dyn_type Spelt.Cell] SpeltCell
attribute [dyn_type Spelt.add] SpeltAdd

#dyn_types Spelt

/-- `core.Cell` represented by an integer, beside an object type named `Cell`. -/
public def speltPolicy : Core.Policy :=
  { primitives := #[(Spelt.Cell.name, .primitive Base.Int.name), (Spelt.add.name, .primitive Base.Int.name)]
    objects := #[{ name := "Cell", fields := #[{ name := "value", type := .app Base.Int.name #[] }] }] }

public section

#dyn_core_env SpeltTarget for Spelt (policy := speltPolicy)

end

/--
info: module spelt {
  func @f(%c.0 : base.Int) -> core.Box {
    entry.0(%c.0 : base.Int):
      %b.0 : core.Box = core.box(%c.0)
      ret(%b.0)
  }
  func @g(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}
-/
#guard_msgs in
#eval show IO Unit from do
  let text := "module spelt {
  func @f(%c.0 : core.Cell) -> core.Box {
    entry.0(%c.0 : core.Cell):
      %b.0 : core.Box = core.box(%c.0)
      ret(%b.0)
  }
  func @g(%x.0 : core.add) -> core.add {
    entry.0(%x.0 : core.add):
      ret(%x.0)
  }
}"
  match ← Module.read Spelt.env text "spelt.dyn" with
  | .error e => IO.println e
  | .ok m =>
    match lower (Lower.Table.ofPolicy Spelt.env SpeltTarget.env) (Lower.Stage.of m) with
    | .error e => IO.println e
    | .ok s => IO.println s.module

/-! ## A table over another source

`Lower.Table.ofPolicy src tgt` reads the policy `tgt` was generated under, whatever source it was
generated for.  Over another source, a primitive the policy does not represent has no image, one
that takes arguments, which the datatype representing a primitive of its name does not, is
refused, and so is a datatype whose image the target does not declare; each beside a primitive
the policy represents and a datatype whose image it declares. -/

/-- A source with two primitives, one represented by a datatype, one by an integer, and a
datatype. -/
public environment BoxedA extends Base where
  namespace b
  type Box
  type Plain
  data Crate where
    | crate
  end b

/-- A source box: a unit. -/
public structure BoxedBox where

/-- A source plain value: an integer. -/
public structure BoxedPlain where
  n : Int

attribute [dyn_type BoxedA.Box] BoxedBox
attribute [dyn_type BoxedA.Plain] BoxedPlain

#dyn_types BoxedA

/-- `b.Box` as a datatype of one constructor, `b.Plain` as an integer. -/
public def boxedPolicy : Core.Policy :=
  { primitives := #[(BoxedA.Box.name, .datatype { name := "Boxing", ctors := #[{ name := "boxing" }] }),
      (BoxedA.Plain.name, .primitive Base.Int.name)] }

public section

#dyn_core_env BoxedTarget for BoxedA (policy := boxedPolicy)

end

/-- Another source with the same primitives' and datatype's names, `b.Box` taking an argument,
and a datatype of its own. -/
public environment BoxedB extends Base where
  namespace b
  type Box (+a)
  type Plain
  data Crate where
    | crate
  data Bin where
    | bin
  end b

/-- `f` takes a value of type `ty`. -/
private def takes (ty : String) : String := s!"module boxed \{
  func @f(%x.0 : {ty}) -> base.Int \{
    entry.0(%x.0 : {ty}):
      ret(1)
  }
}"

/-- Lower `text` over `BoxedB` by the policy's table into `tgt`. -/
private def lowerB (tgt : Env Unit) [base ≼ tgt] [Core.Vocab.env ≼ tgt] [Core.Target tgt]
    (text : String) : IO Unit := do
  match ← Module.read BoxedB.env text "boxed.dyn" with
  | .error e => IO.println e
  | .ok m =>
    match lower (Lower.Table.ofPolicy BoxedB.env tgt) (Lower.Stage.of m) with
    | .error e => IO.println e
    | .ok _ => IO.println "lowers"

/--
info: .f: the table has no image of a type: .b.Plain has no image under the policy
lowers
.f: the table has no image of a type: .b.Box takes arguments, which its representation does not
.f: the table has no image of a type: the image of a type is not a type of the target
lowers
-/
#guard_msgs in
#eval do
  lowerB Target.env (takes "b.Plain")
  lowerB BoxedTarget.env (takes "b.Plain")
  lowerB BoxedTarget.env (takes "b.Box(base.Int)")
  lowerB BoxedTarget.env (takes "b.Bin")
  lowerB BoxedTarget.env (takes "b.Crate")

/-! ## A case over a target generated for another source

A case leaves by its arms in the order of its datatype's constructors, and construction reads a
constructor by name.  So over the target generated for a source whose `t.Tag` is `red` then
`blue`, a source whose `t.Tag` is `blue` then `red` would make `red` and take `blue`'s arm: its
case is refused for the image's order.  A source of the generating order lowers, and so does one
of the other order that only constructs. -/

/-- A source whose `t.Tag` is `red`, then `blue`. -/
public environment TagRedBlue extends Base where
  namespace t
  data Tag where
    | red
    | blue
  end t

#dyn_types TagRedBlue

public section

#dyn_core_env TagTarget for TagRedBlue (policy := policy)

end

/-- A source whose `t.Tag` is `blue`, then `red`. -/
public environment TagBlueRed extends Base where
  namespace t
  data Tag where
    | blue
    | red
  end t

/-- `f` makes `red` and, if `cased`, returns `1` from `red`'s arm and `2` from `blue`'s, else
`1`. -/
private def picks (cased : Bool) : String :=
  let rest := if cased then "      t.Tag.case(%c.0) ^red.0() ^blue.0()
    red.0():
      ret(1)
    blue.0():
      ret(2)" else "      ret(1)"
  s!"module tags \{
  func @f() -> base.Int \{
    entry.0():
      %c.0 : t.Tag = t.red
{rest}
  }
}"

/-- `t.Tag`. -/
private def tag : Name := .str (.str .base "t") "Tag"

/-- `picks cased` over `src`, its arms in `src`'s order, lowered by the policy's table into
`TagTarget`: refused for `refused`, printed, or lowered. -/
private def lowerTag (src : Env Unit) [base ≼ src] (redFirst cased : Bool)
    (refused : Option Lower.Reason := none) : IO Unit := do
  let text := if redFirst then picks cased
    else (picks cased).replace "^red.0() ^blue.0()" "^blue.0() ^red.0()"
  match ← Module.read src text "tags.dyn" with
  | .error e => IO.println e
  | .ok m =>
    match lower (Lower.Table.ofPolicy src TagTarget.env) (Lower.Stage.of m), refused with
    | .error e, some r =>
      unless e.reason == r do throw (.userError s!"refused for another reason: {e}")
      IO.println e
    | .error e, none => throw (.userError s!"refused: {e}")
    | .ok _, some _ => throw (.userError "lowers")
    | .ok _, none => IO.println "lowers"

/--
info: .f:.entry#0:1: the table has no fragment of .t.Tag.case: the image of .t.Tag does not declare its constructors in the source's order, each with as many fields
lowers
lowers
-/
#guard_msgs in
#eval do
  lowerTag TagBlueRed.env false true (refused := some (.fragment tag.caseName (.caseLayout tag)))
  lowerTag TagRedBlue.env true true
  lowerTag TagBlueRed.env false false

end Strata.Dyn.TableOverlapTest
