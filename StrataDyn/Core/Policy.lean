/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Env

set_option autoImplicit false

/-!
# The representation policy of a Core-shaped environment

`coreEnvOf E`, the Core-shaped target of the fragment lowering, is a function of the source
environment `E` under a **representation policy**: what each primitive type of `E` becomes in
Core.  A `Policy` says, for each source primitive by environment name, whether it stays a Core
primitive the target already declares (`base.Int`, `base.Bool`, `base.String`, `base.Unit`) or is
represented by a datatype the target declares, whose constructors and fields the policy spells
out; and under which namespace the target's own declarations go.  Source datatypes need no
entry: each gets an image under that namespace, with the same constructors and its fields' types
mapped.

And the policy declares the **state** the target holds: object types with typed fields, and
globals (`StrataDyn/Core/Heap.lean`).

The policy is a value, so that it serves twice or more: `#dyn_core_env`
(`StrataDyn/Core/Env.lean`) reads it at elaboration time to generate the target environment,
and the passes that write into the target and the conversion to Core
(`StrataDyn/Lower/Convert.lean`) read it at run time, for its naming and its state.  The naming
conventions all follow are here: `targetName`, `imageName`, `testerName`, `selectorName` and
`initialName`.  They join last components, so two declarations of a policy can get one name;
`#dyn_core_env` then refuses the policy, since the environment would declare the name twice.
-/

namespace Strata.Dyn.Core

public section

/-- A field of a constructor of a representation datatype: its name and its type, over the
target environment's names, such as `.app Base.Int.name #[]`. -/
structure Policy.Field where
  name : String
  type : TypeExpr.Raw

/-- A constructor of a representation datatype. -/
structure Policy.Ctor where
  name : String
  fields : Array Policy.Field := #[]

/-- A datatype the target declares to represent a source primitive: its name under the target
namespace, and its constructors.  It takes no type parameters, so the primitive it represents
takes none either. -/
structure Policy.Datatype where
  name : String
  ctors : Array Policy.Ctor

/-- How a source primitive is represented in Core. -/
inductive Policy.Representation where
  /-- As a Core primitive the target already declares, by environment name: `Base.Int.name`.
  A parameterised primitive keeps its arguments, mapped. -/
  | primitive (core : Name)
  /-- As a datatype the target declares. -/
  | datatype (decl : Policy.Datatype)

/-- An object type: its name, which is also the name of the type of a reference to such an
object, and its fields.  A field's type is over the target environment's names, and has an
initial value, which a new object's field holds. -/
structure Policy.Object where
  name : String
  fields : Array Policy.Field
  /-- The fields, by name, that no call changes at an object that exists, whatever the
  callee's frame: those written once, when the object is made. -/
  frozen : Array String := #[]

/-- A global: one variable of the program's state, with its type over the target
environment's names.  It starts at its type's initial value. -/
structure Policy.Global where
  name : String
  type : TypeExpr.Raw
  /-- Whether no operation changes it: a constant of the program, which a function without a
  body does not write and the havoc of the state does not choose. -/
  frozen : Bool := false

/-- What each source primitive becomes, where the target's declarations go, and the object
types and globals the target holds. -/
structure Policy where
  /-- The environment namespace of the target's own declarations: `core`. -/
  targetNamespace : String := "core"
  /-- Each source primitive, by environment name, with its representation.  A primitive without
  an entry has no image, and `#dyn_core_env` rejects it. -/
  primitives : Array (Name × Policy.Representation)
  /-- The object types of the target's heap (`StrataDyn/Core/Heap.lean`). -/
  objects : Array Policy.Object := #[]
  /-- The globals of the target. -/
  globals : Array Policy.Global := #[]

namespace Policy

/-- The representation of the source primitive `src`, if the policy has one. -/
def representation? (p : Policy) (src : Name) : Option Representation :=
  (p.primitives.find? (·.1 == src)).map (·.2)

/-- The name `s` under the target namespace: `core.s`. -/
def targetName (p : Policy) (s : String) : Name := .str (.str .base p.targetNamespace) s

/-- The last component of a name, or `""` for the root. -/
def lastComponent : Name → String
  | .str _ s => s
  | .num _ i => toString i
  | .base => ""

/-- The image of the source datatype `src`: its last component under the target namespace,
`res.Completion ↦ core.Completion`. -/
def imageName (p : Policy) (src : Name) : Name := p.targetName (lastComponent src)

/-- The type a source primitive is represented at, applied to no arguments. -/
def Representation.typeName (p : Policy) : Representation → Name
  | .primitive core => core
  | .datatype d => p.targetName d.name

/-- The head of the target type the source type head `h` maps to, the one rule of the generator
(`#dyn_core_env`) and of the policy's table, in a later stage of the chain: `h` itself if the shared
vocabulary declares it as a type (`shared`: the types of `Core.Vocab` and its ancestors, whose
names are reserved: a source type spelt as one is taken to be it), the image of a source
datatype (`isData`), else the representation of a primitive; none for a primitive the policy
does not represent.  Another declaration of the target, an instruction of the vocabulary or an
object type's reference, is no source type's image by its spelling alone. -/
def headOf (p : Policy) (shared isData : Name → Bool) (h : Name) : Option Name :=
  if shared h then some h
  else if isData h then some (p.imageName h)
  else (p.representation? h).map (·.typeName p)

/-- `s` with its first character in upper case. -/
def capitalize (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: cs => String.ofList (c.toUpper :: cs)

/-- The tester of the constructor whose last component is `ctor`: `isC`, under the target
namespace. -/
def testerName (p : Policy) (ctor : String) : Name := p.targetName ("is" ++ capitalize ctor)

/-- The guarded selector of field `field` of the constructor whose last component is `ctor`:
`getC_field`, under the target namespace. -/
def selectorName (p : Policy) (ctor field : String) : Name :=
  p.targetName ("get" ++ capitalize ctor ++ "_" ++ field)

/-- The initial value of the datatype whose last component is `type`: `initialT`, under the
target namespace.  It is what a cell of that type holds before its first write. -/
def initialName (p : Policy) (type : String) : Name := p.targetName ("initial" ++ capitalize type)

end Policy

/-- **The generator's seal on the environment `env` and the policy it was generated under**:
its constructor is private to this module, and `#dyn_core_env` names it at the pair it
generates; a test reaches it by `import all` of this module.  A seal is evidence for its own
pair only, so a target's seal makes no target of another environment or another policy.  A
guard by name, as `Lower.Sealed`'s chain is: a module that sets out to build it
(`by constructor`) can. -/
structure Target.Seal (env : Env Unit) (policy : Policy) : Prop where
  private mk ::

/-- The policy the Core-shaped environment `env` was generated under, which names its generated
datatypes' accessors and its state.  `#dyn_core_env` declares the instance with the environment,
sealed at that pair (`sealed`), so a pass reads the policy off the environment it works over,
whose datatypes the generator admitted, and is never given another. -/
class Target (env : Env Unit) where
  policy : Policy
  sealed : Target.Seal env policy

end

end Strata.Dyn.Core
