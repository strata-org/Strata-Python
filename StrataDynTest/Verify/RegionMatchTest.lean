/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Verify.RegionMatch
public import StrataDyn.DDMRead
public import StrataDyn.DSL
import StrataDyn.Env.WF
-- The reader and the match run as compiled code below.
meta import StrataDyn.Verify.RegionMatch
meta import StrataDyn.DDMRead
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-! # Two clause regions that are the same code up to the names they define

Modules read from text, each with one extern function `@m.f` whose one `requires` region reads
its argument by position and name from its two parameters, as a front end's clause form does. Each
test compares the region of a function with the region of a form.

* Equal: the form itself; a copy whose values, blocks and value names differ.
* Not equal: the parameters swapped in the declaration, the two operands swapped in the region, the
  position or the name changed, a constant changed, a block added, a branch's targets swapped.
* The renaming is one-to-one: a value or a label of one region is never renamed to two of the
  other, or two to one; a body's exit is never renamed. -/

namespace Strata.Dyn.Verify.RegionMatchTest

open Strata.Dyn Strata.Dyn.Verify.RegionMatch

/-- A value type, an argument read by position and name, a string literal, and a test that may
fail. -/
public environment Args extends Base where
  namespace t
  open base
  /-- A value. -/
  type Value
  /-- The argument of a call with the positional arguments `args` and the keywords `kwargs` at
  position `pos`, or named `name`. -/
  pure insn argOf (args kwargs : Value) (pos : Int) (name : String) : Value
  /-- The string `s` as a value. -/
  pure insn strLit (s : String) : Value
  /-- Whether `k` is in `v`, or the exception to `err`. -/
  reads insn has (k v : Value) (^err (e : Value)) : Bool
  end t

/-- The module `m` with one extern function `@m.f` of the parameters `params`, whose `requires`
region is `region`. -/
private def modOf (region : String) (params : String := "%args.0 : t.Value, %kwargs.0 : t.Value") : String :=
  s!"module m \{
  extern func @m.f({params}) -> base.Bool
    requires \"tag: x\" \{
{region}    }
}
"

/-- The region of the form: `"Key" not in` the argument at position 0, named "page". -/
private def form (arg : String := "%args.0, %kwargs.0, 0, \"page\"") (key : String := "Key")
    (onTrue : String := "false") (onFalse : String := "true") : String :=
  s!"      pre.0():
        %str.0 : t.Value = t.strLit(\"{key}\")
        %page.0 : t.Value = t.argOf({arg})
        %in.0 : base.Bool = t.has(%str.0, %page.0) ^fail.0()
        branch(%in.0) ^then.0() ^else.0()
      then.0():
        ret({onTrue})
      else.0():
        ret({onFalse})
      fail.0(%e.0 : t.Value):
        ret(false)
"

/-- The function `@m.f` of `text`, read in `Args.env`. -/
private def fnOf (text : String) : IO (Func Args.env Info) := do
  match ← Module.read Args.env text "t.dyn" with
  | .error e => throw (IO.userError (toString e))
  | .ok m => match m.raw.funcs.toList with
    | [f] => return f
    | _ => throw (IO.userError "not one function")

/-- The `requires` region of `f`. -/
private def regionOf (f : Func Args.env Info) : IO (Region Args.env Info) :=
  match f.contract.requires.toList with
  | [c] => return c.region
  | _ => throw (IO.userError "not one requires")

/-- Whether the clause region of the function of `text` matches the form's (`form ()`). -/
private def matchesForm (text : String) : IO Bool := do
  let f ← fnOf text
  let g ← fnOf (modOf (form))
  return clauseMatch f.params g.params (← regionOf f) (← regionOf g)

/-- The form, with its values, blocks and value names renamed. -/
private def renamed : String :=
  "      pre.7():
        %s.3 : t.Value = t.strLit(\"Key\")
        %p.9 : t.Value = t.argOf(%args.0, %kwargs.0, 0, \"page\")
        %c.2 : base.Bool = t.has(%s.3, %p.9) ^bad.4()
        branch(%c.2) ^yes.1() ^no.1()
      yes.1():
        ret(false)
      no.1():
        ret(true)
      bad.4(%x.5 : t.Value):
        ret(false)
"

/--
info: true
true
-/
#guard_msgs in
#eval do
  IO.println (← matchesForm (modOf (form)))
  IO.println (← matchesForm (modOf renamed))

-- The parameters are matched by position: with them swapped in the declaration, the region reads
-- the keywords where the form reads the positional arguments.
/-- info: false -/
#guard_msgs in
#eval do IO.println (← matchesForm (modOf (form) (params := "%kwargs.0 : t.Value, %args.0 : t.Value")))

-- The two operands swapped, the position or the name changed, another key, the branch's two
-- results swapped: each is other code.
/--
info: false
false
false
false
false
-/
#guard_msgs in
#eval do
  IO.println (← matchesForm (modOf (form (arg := "%kwargs.0, %args.0, 0, \"page\""))))
  IO.println (← matchesForm (modOf (form (arg := "%args.0, %kwargs.0, 1, \"page\""))))
  IO.println (← matchesForm (modOf (form (arg := "%args.0, %kwargs.0, 0, \"Page\""))))
  IO.println (← matchesForm (modOf (form (key := "Other"))))
  IO.println (← matchesForm (modOf (form (onTrue := "true") (onFalse := "false"))))

-- A branch to the same blocks in the other order is other code, and so is a region with one more
-- block, even one that only passes control on.
/--
info: false
false
-/
#guard_msgs in
#eval do
  IO.println (← matchesForm (modOf ((form).replace "^then.0() ^else.0()" "^else.0() ^then.0()")))
  IO.println (← matchesForm (modOf ((form).replace "      then.0():\n        ret(false)\n"
    "      then.0():\n        jump ^extra.0()\n      extra.0():\n        ret(false)\n")))

-- The renaming is one-to-one: parameters that would name one value of the other function twice,
-- or two of them once, don't match.
/--
info: false
false
-/
#guard_msgs in
#eval do
  let f ← fnOf (modOf (form))
  let r ← regionOf f
  let [a, _] := f.params.toList | throw (IO.userError "not two parameters")
  IO.println (clauseMatch f.params #[a, a] r r)
  IO.println (clauseMatch #[a, a] f.params r r)

/-- The label `s.0`. -/
private def l (s : String) : Label := ⟨.num (.str .base s) 0⟩

-- A value or a label is renamed at most once in each direction, and a body's exit never.
#guard ((({} : Renaming).bindVal ⟨1⟩ ⟨2⟩).bind (·.bindVal ⟨3⟩ ⟨2⟩)).isNone
#guard ((({} : Renaming).bindVal ⟨1⟩ ⟨2⟩).bind (·.bindVal ⟨1⟩ ⟨4⟩)).isNone
#guard ((({} : Renaming).bindVal ⟨1⟩ ⟨2⟩).bind (·.bindVal ⟨3⟩ ⟨4⟩)).isSome
#guard ((({} : Renaming).bindLabel (l "a") (l "b")).bind (·.bindLabel (l "c") (l "b"))).isNone
#guard ((({} : Renaming).bindLabel (l "a") (l "b")).bind (·.bindLabel (l "a") (l "d"))).isNone
#guard (({} : Renaming).bindLabel Label.exit (l "b")).isNone
#guard (({} : Renaming).bindLabel (l "a") Label.exit).isNone

end Strata.Dyn.Verify.RegionMatchTest
