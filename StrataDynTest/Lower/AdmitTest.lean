/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
import StrataDyn.DSL
import StrataDyn.Core.Admit
import all StrataDyn.Core.Policy
import StrataDyn.Lower.Convert
import StrataDyn.DDMRead
import StrataDynTest.Lower.ToyEnv
import StrataDynTest.Lower.Envs
import StrataDynTest.Lower.BoxedMapTest
import StrataDynTest.Lower.MapKeyClashTest
meta import StrataDyn.Core.Admit
meta import StrataDyn.Lower.Convert
meta import StrataDyn.DDMRead
meta import StrataDynTest.Lower.ToyEnv
meta import StrataDynTest.Lower.Envs
meta import StrataDynTest.Lower.BoxedMapTest
meta import StrataDynTest.Lower.MapKeyClashTest
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The admission of a generated environment

`Core.Ref.admit` admits every target the suites generate: `CoreToy`, `CoreRes`, `CoreBoxed` and
`CoreClash` here, two of them of one namespace, and beside them those a test keeps to itself
(`IntToy` and `CorePlain`, `ScalarToy`, `InitialValueTest`'s, `TargetNameTest`'s).
Each check it makes refuses a hand-built environment, or a generated one under another policy,
which `admit` takes as given, at the declaration it names; each such one's twin differs from it
in the one feature, and is admitted.  The refusals are compared as values; the two places a user
reads one, the generator's error and the conversion's, pin its text.

Three checks no environment that reads fails: the distinct Core names (a datatype is never named as
the base's types, and Core's names are injective), Core's datatypes (the type adapter compiles the
environment's own), and Core's blocks (each datatype one block, under a name of its own).  Nor
does the counter: a policy has one exactly where it has objects, at the integers.
-/

namespace Strata.Dyn.AdmitTest

open LowerTest

/-- The admission's refusal of `env` under `policy`, none where it admits it. -/
private def refusal (env : Env Unit) [base ≼ env] (policy : Core.Policy) :
    Option Core.Ref.Refusal :=
  match Core.Ref.admit env policy with
  | .ok _ => none
  | .error r => some r

/-- The name `core.s`. -/
private def core (s : String) : Name := .str (.str .base "core") s

/-! ## The generated targets -/

#guard refusal CoreToy.env (Core.Target.policy CoreToy.env) == none
#guard refusal CoreRes.env (Core.Target.policy CoreRes.env) == none
#guard refusal BoxedMapTest.CoreBoxed.env (Core.Target.policy BoxedMapTest.CoreBoxed.env) == none
#guard refusal MapKeyClashTest.CoreClash.env (Core.Target.policy MapKeyClashTest.CoreClash.env) ==
  none


/-! ## A twin per check -/

/-- A policy that represents no primitive. -/
private def plain : Core.Policy := { primitives := #[] }

private def int : TypeExpr.Raw := .app Base.Int.name #[]

private def bool : TypeExpr.Raw := .app Base.Bool.name #[]

/-- An instruction of no kind the description knows; its twin is the vocabulary alone. -/
environment Mystery extends Core.Vocab where
  namespace core
  open base
  pure insn mystery : Int
  end core

#guard refusal Mystery.env plain == some (.unclassified (core "mystery"))
#guard refusal Core.Vocab.env plain == none

/-- A datatype `Map` under the target's namespace, which is the vocabulary's name. -/
environment MapNamed extends Base where
  namespace core
  data Map where
    | one
  end core

/-- `MapNamed`'s twin: the datatype under a name of its own. -/
environment MapsNamed extends Base where
  namespace core
  data Maps where
    | one
  end core

#guard refusal MapNamed.env plain == some (.primitiveAsDatatype (core "Map"))
#guard refusal MapsNamed.env plain == none

/-- A datatype `cpString` under the target's namespace, named as one of Core's string sorts.  It is
admitted: the type adapter gives it its own escaped Core name (`$dyn…`), never `cpString`. -/
environment CpStringNamed extends Base where
  namespace core
  data cpString where
    | one
  end core

#guard refusal CpStringNamed.env plain == none

/-- A block of one datatype `name`, of one constructor without arguments. -/
private def oneBlock (name : String) : List (Lambda.MutualDatatype Unit) :=
  [[{ name, typeArgs := [], constrs := [{ name := ⟨s!"{name}.one", ()⟩, args := [] }]
      constrs_ne := rfl }]]

-- The reserved-name refusal is `Covered`'s: a block a Core name `cpString` declares would be read
-- as the built-in string sort; the same block under another name is covered.
#guard !CoreTypes.Model.Covered (oneBlock "cpString")
#guard CoreTypes.Model.Covered (oneBlock "cpStrings")

/-- A datatype without a constructor, so without a value. -/
environment Void extends Core.Vocab where
  namespace core
  data Void where
  end core

/-- `Void`'s twin: one constructor. -/
environment Unit1 extends Core.Vocab where
  namespace core
  data Void where
    | void
  end core

#guard refusal Void.env plain == some (.unwitnessed (core "Void"))
#guard refusal Unit1.env plain == none

/-- A datatype of two constructors whose testers share a name, and that tester: the description
reads the first constructor's, the conversion the last's. -/
environment Testers extends Core.Vocab where
  namespace core
  open base
  data T where
    | foo
    | Foo
  pure insn isFoo (v : core.T) : Bool
  end core

/-- `Testers`' twin: the second constructor named apart. -/
environment Tester extends Core.Vocab where
  namespace core
  open base
  data T where
    | foo
    | Bar
  pure insn isFoo (v : core.T) : Bool
  end core

#guard refusal Testers.env plain == some (.dispatch (core "isFoo"))
#guard refusal Tester.env plain == none

/-- A state variable's read declared `pure`, which its rule is not. -/
environment Getter extends Core.Vocab where
  namespace core
  open base
  pure insn varGet_g : Bool
  writes insn varSet_g (value : Bool) : Unit
  end core

/-- `Getter`'s twin: the read declared `reads`. -/
environment Reader extends Core.Vocab where
  namespace core
  open base
  reads insn varGet_g : Bool
  writes insn varSet_g (value : Bool) : Unit
  end core

/-- `Reader` with the read at another type than the state variable's. -/
environment Misread extends Core.Vocab where
  namespace core
  open base
  reads insn varGet_g : Int
  writes insn varSet_g (value : Bool) : Unit
  end core

/-- One global `g` of the type `ty`. -/
private def global (ty : TypeExpr.Raw) : Core.Policy :=
  { primitives := #[], globals := #[{ name := "g", type := ty }] }

#guard refusal Getter.env (global bool) == some (.effect (core "varGet_g"))
#guard refusal Reader.env (global bool) == none
#guard refusal Misread.env (global bool) == some (.signature (core "varGet_g"))

/-- A constructor named as a later datatype's initial value. -/
environment Twice extends Core.Vocab where
  namespace core
  open base
  data E where
    | initialD (x : Int)
  data D where
    | none
  end core

/-- `Twice`'s twin: the constructor named apart. -/
environment Once extends Core.Vocab where
  namespace core
  open base
  data E where
    | made (x : Int)
  data D where
    | none
  end core

#guard refusal Twice.env plain == some (.operationTwice (core "initialD"))
#guard refusal Once.env plain == none

/-- A reference datatype of one constructor holding an integer, named otherwise than the policy's
object's. -/
environment Renamed extends Core.Vocab where
  namespace core
  open base
  data Value where
    | RefValue (addr : Int)
  end core

/-- `Renamed`'s twin: the constructor the policy names. -/
environment Named extends Core.Vocab where
  namespace core
  open base
  data Value where
    | refValue (addr : Int)
  end core

/-- One object `Value` without fields. -/
private def valueObject : Core.Policy :=
  { primitives := #[], objects := #[{ name := "Value", fields := #[] }] }

#guard refusal Renamed.env valueObject == some (.policyDatatype (core "Value"))
#guard refusal Named.env valueObject == none

-- A policy's datatype named as the base's; its twin is the base under no such datatype.
#guard refusal base { primitives := #[(Toy.Value.name, .datatype
    { name := "Unit", ctors := #[{ name := "unit" }] })], targetNamespace := "base" } ==
  some (.policyDatatypeHead (.str (.str .base "base") "Unit"))
#guard refusal base plain == none

/-! The generated `CoreToy` under a policy one feature away from its own, which admits it, and the
vocabulary under a global's type that applies `base.Int` to an argument. -/

-- A state variable of a reference.
#guard refusal CoreToy.env { toyPolicy with
    globals := toyPolicy.globals.push { name := "cell", type := .app Base.Ref.name #[int] } } ==
  some (.stateNotPlain "cell")
-- A state variable of a type applied to an argument it does not take; its twin, the type alone.
#guard refusal Core.Vocab.env
    { primitives := #[], globals := #[{ name := "n", type := .app Base.Int.name #[int] }] } ==
  some (.stateIllFormed "n")
#guard refusal Core.Vocab.env { primitives := #[], globals := #[{ name := "n", type := int }] } ==
  none
-- A state variable of a map keyed by floats, whose keys Dyn compares by `==` and Core by identity;
-- its twin, keyed by the integers.
#guard refusal Core.Vocab.env { primitives := #[], globals :=
    #[{ name := "m", type := .app Core.Vocab.Map.name #[.app Base.Float64.name #[], int] }] } ==
  some (.floatKey "m")
#guard refusal Core.Vocab.env { primitives := #[], globals :=
    #[{ name := "m", type := .app Core.Vocab.Map.name #[int, int] }] } == none
-- A policy's datatype that is not the environment's.
#guard refusal CoreToy.env { toyPolicy with
    primitives := #[(Toy.Value.name, .datatype { name := "Value", ctors := #[{ name := "unit" }] })]
  } == some (.policyDatatype (core "Value"))
-- Two state variables of one name.
#guard refusal CoreToy.env { toyPolicy with globals := toyPolicy.globals ++ toyPolicy.globals } ==
  some (.stateVarTwice "count")
-- An object whose reference type is not a reference.
#guard refusal CoreToy.env { toyPolicy with
    objects := toyPolicy.objects.push { name := "Value", fields := #[] } } ==
  some (.notReference "Value")

/-! ## The conversion over a target the admission refuses

The conversion runs the admission on its own environment and the target's policy, so a target
built by hand, which the generator would have refused, converts nothing: `Testers`, sealed here
by `import all` of `Core/Policy.lean`, is refused for its dispatch at the module.  Twin: `Tester`,
whose second constructor is named apart. -/

/-- The conversion's verdict on the module `text` over `env` under the target `t`. -/
private def converted (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] (t : Core.Target env)
    (text : String) : IO String := do
  let _ := t
  let .ok m ← Module.read env text "toy.dyn" | throw <| .userError "module did not read"
  if h : DemotedUnder Core.keepsRegions m.raw then
    return match Lower.toCore (.first m h) with
      | .error e => toString e
      | .ok _ => "converted"
  else throw <| .userError "module not demoted"

/-- A module of one function that returns `true`. -/
private def yes : String := "module toy {
  func @toy.f() -> base.Bool {
    entry.0():
      ret(true)
  }
}"

/--
info: .toy: the target is not admitted: the conversion reads .core.isFoo as another operation than the target's
converted
-/
#guard_msgs in
#eval do
  IO.println (← converted Testers.env ⟨plain, ⟨⟩⟩ yes)
  IO.println (← converted Tester.env ⟨plain, ⟨⟩⟩ yes)

end Strata.Dyn.AdmitTest
