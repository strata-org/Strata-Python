/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Base
public import StrataDyn.Exec
public import StrataDyn.Exec.Base
public import StrataDyn.Core.Vocab
public import StrataDyn.Core.Env
import StrataDyn.Env.WF
import StrataDyn.DSL

set_option autoImplicit false

/-!
# A Core-shaped target for hand-written toys

`CoreToy` is `coreEnvOf Toy` under `toyPolicy`: the conversion's tests write their modules over
it directly, as the stages before the conversion leave them.  The policy represents the source's
one primitive, `toy.Value`, by a datatype of three constructors: a boxed integer, an exceptional
value, and `unit`, which shares its last name with the base's `Unit` constructor.  It declares two
object types and a global: a `Cell` with one integer field; a `List` with a sequence of integers
and a map from strings to booleans; and the integer `count`.  So the target has testers and
guarded selectors, the allocation counter and one map per field, and the global, each with its
rules, and a module over it runs on Dyn's engine.
-/

namespace Strata.Dyn.LowerTest

/-- The source: one primitive, and one operation on the base's integers. -/
public environment Toy extends Base where
  namespace toy
  open base
  type Value
  pure insn succ (val : Int) : Int
  end toy

/-- A source value: an integer, the exceptional value, or the unit value. -/
public inductive ToyValue where
  | integer (value : Int)
  | exceptional
  | unit
  deriving Repr, DecidableEq

attribute [dyn_type Toy.Value] ToyValue

#dyn_types Toy

namespace ToyRules

@[expose] public section

@[dyn_sem Toy.succ] def succ (n : Int) : Int := n + 1

end
end ToyRules

#dyn_coverage Toy (complete)

private def int : TypeExpr.Raw := .app Base.Int.name #[]

/-- The representation policy of `Toy`: its value a datatype, two object types and a global. -/
public def toyPolicy : Core.Policy where
  primitives := #[(Toy.Value.name, .datatype {
    name := "Value"
    ctors := #[{ name := "integer", fields := #[{ name := "value", type := int }] },
               { name := "exceptional" },
               { name := "unit" }] })]
  objects := #[
    { name := "Cell", fields := #[{ name := "value", type := int }] },
    { name := "List", fields := #[
        { name := "elems", type := .app Base.Sequence.name #[int] },
        { name := "marks"
          type := Core.Policy.mapType (.app Base.String.name #[]) (.app Base.Bool.name #[]) }] }]
  globals := #[{ name := "count", type := int }]

public section

#dyn_sem_table ToySem for Toy

#dyn_core_env CoreToy for Toy (policy := toyPolicy)

/-- The toys' policy under the namespace `other`, its value with the constructors `ok` and `error`
too, the last components of the base's `Except`'s. -/
@[expose] def otherPolicy : Core.Policy :=
  { toyPolicy with
    targetNamespace := "other"
    primitives := #[(Toy.Value.name, .datatype {
      name := "Value"
      ctors := #[
        { name := "integer", fields := #[{ name := "value", type := .app Base.Int.name #[] }] },
        { name := "exceptional" }, { name := "unit" }, { name := "ok" },
        { name := "error", fields := #[{ name := "err", type := .app Base.Int.name #[] }] }] })] }

#dyn_core_env OtherToy for Toy (policy := otherPolicy)

end

end Strata.Dyn.LowerTest
