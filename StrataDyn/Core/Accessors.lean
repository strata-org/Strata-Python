/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Core.Policy
public import StrataDyn.Core.Vocab
public import Std.Data.HashMap
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The accessors of a Core-shaped environment, by name

A Core-shaped environment declares, per constructor of its datatypes, a tester and, per field, a
guarded selector, and per datatype an initial value, each named as its declarer names it
(`Core.Policy.testerName`, `selectorName`, `initialName`).
`Accessors.ofPolicy` reads the datatypes off the environment (`Env.entries`) and indexes their
constructors under those names, so that a pass that meets an instruction can ask by its name
which accessor it is: Convert (`StrataDyn/Lower/Convert.lean`), to emit Core's tester and
destructor, and a local without a value for an initial value.

Each name joins last components under its declarer's namespace (`Accessors.naming`).  The
vocabulary declares the testers and guarded selectors of the base's `Except` under `core`
(`Core.Vocab.isOk`, …), whatever namespace the policy gives the target, and the base's `Unit`
has none; the generator declares a generated datatype's under the policy's namespace, and its
initial value only where it has a constructor without fields.  Two datatypes can share a joined
name: the base's `Except` has a constructor `error`, and a policy's datatype may too.  The
environment declares each name once, since `#dyn_core_env` refuses a policy under which two of
its declarations would share one; so the index holds a name only for the datatype the
environment declares it of, read off the declaration: a tester's and a selector's first operand
is of that datatype, and neither is a constructor.  An initial value is indexed only as the
generator declares one: an operation that is no constructor, takes no operands and returns the
datatype.  The name alone does not say, since a name its declarer leaves free can be another
declaration's, such as a constructor of another datatype.
-/

namespace Strata.Dyn.Core

public section

/-- A constructor of a datatype of the environment: its name, its datatype's, its fields, and
the constructors of its datatype, itself among them. -/
structure Constructor where
  name : Name
  datatype : Name
  fields : Array String
  siblings : Array Name

/-- A field of a constructor. -/
structure Field where
  ctor : Constructor
  index : Nat

/-- The constructors of an environment's datatypes by the names of their accessors: by tester,
and their fields by guarded selector; and the datatypes by the names of their initial values. -/
structure Accessors where
  testers : Std.HashMap Name Constructor := {}
  selectors : Std.HashMap Name Field := {}
  initials : Std.HashMap Name Name := {}

/-- Whether `t` is the datatype `d` at some arguments. -/
private def isData (d : Name) : TypeExpr.Raw → Bool
  | .app h _ => h == d
  | _ => false

/-- Whether `env` declares `name` an operation on the datatype `d`: no constructor, since a
constructor is no tester or selector, and its first operand is of type `d`. -/
private def declaresOn (env : Env Unit) (d name : Name) : Bool :=
  match env.get? name with
  | some (.insn (isig := isig) _) =>
    (env.ctorAddr? name).isNone && isig.argTypes[0]?.any (isData d ·.type.toRaw)
  | _ => false

/-- Whether `env` declares `name` an initial value of the datatype `d` as `#dyn_core_env`
declares one: an operation that is no constructor, takes no operands and returns a `d`. -/
private def declaresInitial (env : Env Unit) (d name : Name) : Bool :=
  match env.get? name with
  | some (.insn (isig := isig) _) =>
    (env.ctorAddr? name).isNone && isig.argTypes.isEmpty && isig.variadic.isNone &&
      isig.returnType.any (isData d ·.toRaw)
  | _ => false

/-- The namespace the vocabulary declares its accessors of the base's `Except` under
(`Core.Vocab.isOk`, …), the default of a target's own. -/
private def vocabularyNamespace : String := "core"

/-- **The policy whose names the accessors of the datatype `dt` take**: for a datatype the
vocabulary declares, the base's `Unit` and `Except`, the vocabulary's namespace `core`, whatever
namespace `policy` gives the target; for any other, `policy` itself, as `#dyn_core_env` declares
them. -/
def Accessors.naming (policy : Policy) (dt : Name) : Policy :=
  if (Vocab.env.typeOf? dt).isSome then { policy with targetNamespace := vocabularyNamespace }
  else policy

/-- The accessors `env` declares of its datatypes, each by the name it is declared under
(`Accessors.naming`). -/
def Accessors.ofPolicy (env : Env Unit) (policy : Policy) : Accessors := Id.run do
  let mut ix : Accessors := {}
  for e in env.entries do
    let .data g := e | continue
    for d in g.members do
      let dt := d.decl.name
      let policy := Accessors.naming policy dt
      let initial := policy.initialName (Policy.lastComponent dt)
      if d.ctors.any (·.args.isEmpty) && declaresInitial env dt initial then
        ix := { ix with initials := ix.initials.insert initial dt }
      let siblings := d.ctors.map (·.name)
      for c in d.ctors do
        let ctor : Constructor :=
          { name := c.name, datatype := dt, fields := c.args.map (·.name), siblings }
        let last := Policy.lastComponent c.name
        let tester := policy.testerName last
        if declaresOn env dt tester then
          ix := { ix with testers := ix.testers.insert tester ctor }
        for h : i in [:c.args.size] do
          let selector := policy.selectorName last c.args[i].name
          if declaresOn env dt selector then
            ix := { ix with selectors := ix.selectors.insert selector ⟨ctor, i⟩ }
  return ix

end

end Strata.Dyn.Core
