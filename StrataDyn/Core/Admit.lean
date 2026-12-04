/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Core.Admit.Dispatch
public import StrataDyn.Core.Admit.Blocks
public import StrataDyn.Lower.Convert.Types

set_option autoImplicit false

/-!
# The admission of a generated environment

What a generated environment and its policy must be for the conversion to Core (`admit`): its
description reads (`Desc.ofEnv`); every instruction is covered (`Desc.refusal?`); the
description's heads have distinct Core names (`Desc.namesDistinct`); every datatype has a value
(`Desc.witnessed`); the datatypes Core declares for the environment are the description's
(`Desc.agrees`); the conversion reads every generated datatype operation as the description does
(`Desc.dispatchAgrees`); those blocks are covered (`ConvertSound.EnvCovered`); and the threaded
heap's conditions hold (`StagesSound.threadTarget`).  The Core types of plain tags
(`Desc.coreTyOf`) and of nominal heads (`Desc.coreName`) are what the checks compare.

Each check is decided by its Boolean, so that a success is their conjunction; only a failure looks
for the declaration its refusal names (`Refusal`), by the check's own test.
-/

namespace Strata.Dyn.Core.Ref

open Exec Lambda
open CoreTypes (typeName)

@[expose] public section

/-- The first element of `l` that occurs in it twice, if any. -/
def firstDuplicate {β : Type} [BEq β] (l : List β) : Option β := l.find? fun x => l.count x > 1

namespace Desc

variable (d : Desc)

/-! ## Core's nominal types -/

/-- The heads Core reads nominally, by their Core names: a ref, the unit, a float, an `Except`, a
set of locations, and the generated datatypes. -/
def nominals : List (String × Nat) :=
  [(typeName Base.Ref.name, 0), (typeName Base.Unit.name, 2), (typeName Base.Float64.name, 5),
   (typeName Base.Except.name, 8), (typeName Base.Loc.name, 9)] ++
  d.datas.zipIdx.map fun (dt, i) => (typeName dt.name, i + firstHead)

/-- The Core name of a head Core reads nominally. -/
def coreName (h : Nat) : String := ((d.nominals.find? (·.2 == h)).map (·.1)).getD ""

/-! ## Core's types of plain tags -/

/-- The Core type of a head applied to Core types: Core's built-ins for the vocabulary's
integers, Booleans, strings, sequences and maps, and every other head's Core name. -/
def coreTyApp (h : Nat) (xs : List LMonoTy) : LMonoTy :=
  match h, xs with
  | 3, [] => .tcons "bool" []
  | 4, [] => .tcons "int" []
  | 6, [] => .tcons "string" []
  | 7, [a] => .tcons "Sequence" [a]
  | 10, [k, v] => .tcons "Map" [k, v]
  | h, xs => .tcons (d.coreName h) xs

mutual
/-- **The Core type of a plain tag**, its heads' Core types applied to its arguments'. -/
def coreTyOf : Ty → LMonoTy
  | .app h args => d.coreTyApp h (coreTysOf args)
  | .list _ => .tcons "" []

/-- `coreTyOf` of each tag. -/
def coreTysOf : List Ty → List LMonoTy
  | [] => []
  | t :: ts => coreTyOf t :: coreTysOf ts
end

/-- Whether every head Core reads nominally has its own Core name. -/
def namesDistinct : Bool := (d.nominals.map (·.1)).Nodup

/-! ## Datatypes -/

/-- The Core names of a generated datatype's constructors, in order: each constructor's, its
tester's and its fields'. -/
def coreNames (dt : Data) : List (String × String × List String) :=
  dt.ctors.map fun c => (CoreTypes.constructorName c.name, CoreTypes.testerName dt.name c.name,
    c.fields.map fun f => CoreTypes.fieldName c.name f.1)

/-- Whether the Core datatype `D` is the datatype `dt` of the description: its name `dt`'s Core
name, no type parameters, its constructors, testers and fields named as `dt`'s, in order, and its
constructors' fields at the Core types of `dt`'s fields' tags. -/
def IsData (D : LDatatype Unit) (dt : Data) : Prop :=
  D.name = typeName dt.name ∧ D.typeArgs = [] ∧
    D.constrs.map (fun c => (c.name.name, c.testerName, c.args.map (·.1.name))) = coreNames dt ∧
    D.constrs.map (fun c => c.args.map (·.2)) = dt.ctors.map fun c => c.tags.map d.coreTyOf

instance (D : LDatatype Unit) (dt : Data) : Decidable (d.IsData D dt) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The fields' Core types of each constructor of a Core datatype. -/
abbrev fieldTypes (D : LDatatype Unit) : List (List LMonoTy) := D.constrs.map fun c => c.args.map (·.2)

/-! ## Inhabited datatypes -/

/-- Whether the tag `t` has a value, given which datatypes have one (`w`). -/
def inhabitedTag (w : Nat → Bool) : Ty → Bool
  | .app 2 [] | .app 3 [] | .app 4 [] | .app 5 [] | .app 6 [] | .app 7 [_] | .app 9 [] => true
  | .app 8 [_, a] => inhabitedTag w a
  | .app 10 [_, v] => inhabitedTag w v
  | .app (i + 11) [] => w i
  | _ => false

/-- Whether the datatype `dt` has a value, given which earlier datatypes have one, `acc` by
position: a constructor whose fields' tags all have one. -/
def Data.inhabited (acc : List Bool) (dt : Data) : Bool :=
  dt.ctors.any fun c => c.tags.all (inhabitedTag (acc.getD · false))

/-- Which datatypes have a value, in turn: each from those before it. -/
def inhabitedData : List Bool :=
  d.datas.foldl (fun acc dt => acc ++ [dt.inhabited acc]) []

/-- Whether every datatype of the description has a value, its fields plain below its head. -/
def witnessed : Bool :=
  d.inhabitedData.all id && d.datas.zipIdx.all fun (dt, i) => dt.plain (i + firstHead)

/-! ## The environment's check -/

/-- The datatypes Core declares, from the type adapter's declarations of `env`. -/
def coreDatatypes (env : Env Unit) : List (LDatatype Unit) :=
  (CoreTypes.compile env Convert.representation).flatMap fun
    | .data b => b
    | _ => []

/-- The generated datatype the Core datatype `D` is, with its position: plain below its head, its
fields at the Core types of their tags. -/
def generatedAt? (D : LDatatype Unit) : Option (Data × Nat) :=
  d.datas.zipIdx.find? fun (dt, i) => decide (d.IsData D dt) && dt.plain (i + firstHead)

/-- What a Core datatype of the environment is: the base's `Unit`, one constructor without fields;
the base's `Except`, `ok` of its second parameter then `error` of its first; or a generated
datatype of the description (`generatedAt?`). -/
def agreesAt (D : LDatatype Unit) : Bool :=
  if D.name = typeName Base.Unit.name then D.typeArgs.isEmpty && fieldTypes D == [[]]
  else if D.name = typeName Base.Except.name then
    match D.typeArgs with
    | [e, a] => e != a && fieldTypes D == [[.ftvar a], [.ftvar e]]
    | _ => false
  else (d.generatedAt? D).isSome

/-- **Whether Core's datatypes are the description's**: each is the base's `Unit` or `Except`, or a
generated datatype at the Core types of its fields' tags (`agreesAt`), and every generated
datatype has one. -/
def agrees (env : Env Unit) : Bool :=
  let ds := coreDatatypes env
  ds.all d.agreesAt && d.datas.all fun dt => ds.any fun D => decide (d.IsData D dt)

end Desc

end

end Strata.Dyn.Core.Ref

namespace Strata.Dyn.ConvertSound

open Lambda

public section

/-- The datatype blocks among type declarations. -/
@[expose] def typeBlocks (ts : List _root_.Core.TypeDecl) : List (MutualDatatype Unit) :=
  ts.filterMap fun
    | .data b => some b
    | _ => none

open Strata.Dyn.CoreTypes.Model in
/-- **The environment's datatypes are covered**: the blocks the type adapter declares for them are
covered (`Covered`).  A Boolean of the environment alone, decided by evaluation. -/
abbrev EnvCovered (env : Env Unit) : Prop :=
  Covered (typeBlocks (CoreTypes.compile env Convert.representation)) = true

end

end Strata.Dyn.ConvertSound

namespace Strata.Dyn.StagesSound

open Core.Ref (Desc)

@[expose] public section

/-- The effect a generated operation has: a write of a state variable, a new object and a write of
a field change the world; a read of either reads it; the datatypes' operations and the constant
map do neither. -/
def genEffect : Core.Ref.Desc.Gen → Effect
  | .varSet _ | .heapNew _ | .heapSet _ _ => .writes
  | .varGet _ | .heapGet _ _ => .reads
  | .ctor .. | .case _ | .tester .. | .selector .. | .initial _ | .mapConst _ => .pure

/-- Whether every generated operation of `env` declares the effect its rule has (`genEffect`),
under the description `d`. -/
def effectsDeclared (env : Env Unit) (d : Core.Ref.Desc) : Bool :=
  env.entries.toList.all fun
    | .insn (isig := isig) r => (d.ops.lookup r.name).all fun g => isig.effect == genEffect g
    | _ => true

/-- Whether the policy's description of the datatype `dt` is the environment's datatype of its
name: the same constructors, in order, each with the same fields, by name and type. -/
def primitiveAgrees (env : Env Unit) [base ≼ env] (policy : Core.Policy)
    (dt : Core.Policy.Datatype) : Bool :=
  let fields (c : Core.Policy.Ctor) : List (String × TypeExpr.Raw) :=
    c.fields.toList.map fun f => (f.name, f.type)
  env.entries.any fun
    | .data g => g.members.any fun m =>
      m.decl.name == policy.targetName dt.name &&
        m.ctors.toList.map (fun c => (c.name, c.args.toList.map fun a => (a.name, a.type.toRaw))) ==
          dt.ctors.toList.map fun c => (policy.targetName c.name, fields c)
    | _ => false

/-- **What the threaded heap needs of a target**, decided once per target by evaluation:

* no state variable's tag holds a closure or a cell (`Desc.plainBelow`);
* a target with objects has an allocation counter; a scalar target needs none;
* each datatype the policy describes (`Core.Policy.Representation.datatype`) is the
  environment's (`primitiveAgrees`);
* the description's state variables have pairwise distinct names: the description makes a
  world slot and a setter row per variable the policy declares (`Core/Heap.lean` concatenates
  them), and a name links to its first row, so a second variable of a name would be one no
  setter writes;
* every generated operation declares the effect it has (`effectsDeclared`);
* every object's reference type is a reference (`Desc.isRef`): one constructor, holding the
  address;
* the description's operations have pairwise distinct names: the description links a name to its
  first row, and the policy says what a name is, so a datatype's constructor named as a heap
  instruction would be read as either;
* every object's reference type declares the policy's constructor of its address, by its name,
  not just the shape of its one integer field;
* no datatype the policy describes is named as a head of the base's (`Core.Ref.head`, such as
  `base.Unit` or `base.Except` under the target namespace `base`), whose tag a value of it would
  take.

For each declared allocation instruction, the initial values a new object's fields take
(`Core.Policy.initializer`) are the description's: the instruction is covered (`Desc.shape?`)
only where each field's type has one (`Desc.hasInitial`), and the two agree there by
construction: the base's literals, the empty sequence, the constant map, a datatype's `initial`
operation. -/
def threadTarget (env : Env Unit) [base ≼ env] (d : Desc) (policy : Core.Policy) : Bool :=
  d.vars.all (fun v => Desc.plainBelow (Core.Ref.firstHead + d.datas.length) v.tag) &&
    (d.objects.isEmpty || d.counterOk) &&
    policy.primitives.all (fun
      | (_, .datatype dt) => primitiveAgrees env policy dt
      | _ => true) &&
    decide (d.vars.map (·.name)).Nodup &&
    effectsDeclared env d &&
    d.objects.all (fun o => d.isRef o.ref) &&
    decide (d.ops.map (·.1)).Nodup &&
    policy.objects.all (fun o => primitiveAgrees env policy o.datatype) &&
    policy.primitives.all (fun
      | (_, .datatype dt) => (Core.Ref.head (policy.targetName dt.name)).isNone
      | _ => true)

/-- **Why the threaded heap does not have what it needs of `env`** under `d` and `policy`, where
`threadTarget` is false: the first of its conditions that fails, at the declaration it fails at. -/
def threadRefusal (env : Env Unit) [base ≼ env] (d : Desc) (policy : Core.Policy) :
    Core.Ref.Refusal :=
  let datatypeAgrees : Name × Core.Policy.Representation → Bool := fun
    | (_, .datatype dt) => primitiveAgrees env policy dt
    | _ => true
  let datatypeHead? : Name × Core.Policy.Representation → Option Name := fun
    | (_, .datatype dt) =>
      if (Core.Ref.head (policy.targetName dt.name)).isSome then some (policy.targetName dt.name)
      else none
    | _ => none
  let effectFails? : Env.Entry env → Option Name := fun
    | .insn (isig := isig) r =>
      if (d.ops.lookup r.name).all fun g => isig.effect == genEffect g then none else some r.name
    | _ => none
  if let some v := d.vars.find? fun v =>
      !Desc.plainBelow (Core.Ref.firstHead + d.datas.length) v.tag then
    if Desc.holdsHandle v.tag then .stateNotPlain v.name else .stateIllFormed v.name
  else if !(d.objects.isEmpty || d.counterOk) then .noCounter
  else if let some (_, .datatype dt) := policy.primitives.find? (!datatypeAgrees ·) then
    .policyDatatype (policy.targetName dt.name)
  else if let some v := Core.Ref.firstDuplicate (d.vars.map (·.name)) then .stateVarTwice v
  else if let some n := env.entries.toList.findSome? effectFails? then .effect n
  else if let some (o, _) := (policy.objects.toList.zip d.objects).find? fun (_, o) =>
      !d.isRef o.ref then .notReference o.name
  else if let some n := Core.Ref.firstDuplicate (d.ops.map (·.1)) then .operationTwice n
  else if let some o := policy.objects.find? fun o => !primitiveAgrees env policy o.datatype then
    .policyDatatype (policy.targetName o.datatype.name)
  else .policyDatatypeHead ((policy.primitives.toList.findSome? datatypeHead?).getD .base)

end

end Strata.Dyn.StagesSound

namespace Strata.Dyn.Core.Ref

open Exec Lambda
open CoreTypes (typeName)
open CoreTypes.Model (Covered blockNames coveredFrom)

@[expose] public section

/-- The first datatype of the blocks `bs`, past those of the blocks before them (`earlier`), whose
block is not covered (`coveredFrom`), `all` being the names of every block's datatypes. -/
def uncoveredFrom (all : List String) : List String → List (MutualDatatype Unit) → Option String
  | _, [] => none
  | earlier, b :: bs =>
    if coveredFrom all earlier [b] then uncoveredFrom all (earlier ++ b.map (·.name)) bs
    else b.head?.map (·.name)

namespace Desc

variable (d : Desc)

/-- The first datatype that has no value or is not plain below its head (`witnessed`). -/
def unwitnessedName : Name :=
  (((d.datas.zip d.inhabitedData).zipIdx.find? fun ((dt, w), i) =>
    !w || !dt.plain (i + firstHead)).map (·.1.1.name)).getD .base

/-- The Core name of the first datatype that is not the description's, or of the description's
first datatype that Core does not declare (`agrees`). -/
def disagreeingName (env : Env Unit) : String :=
  let ds := coreDatatypes env
  match ds.find? (!d.agreesAt ·) with
  | some D => D.name
  | none => ((d.datas.find? fun dt => !ds.any fun D => decide (d.IsData D dt)).map
      (typeName ·.name)).getD ""

/-- The first instruction of `env` that the conversion reads as another operation than the
description's (`dispatchAgrees`). -/
def dispatchName (env : Env Unit) (p : Policy) : Name :=
  let ix := Accessors.ofPolicy env p
  (env.entries.toList.findSome? fun
    | .insn r =>
      if (indexIn ([] : List (Name × Unit)) r.name).isSome then none
      else match d.ops.lookup r.name with
        | some (.case _) =>
          if !readsFirst p r.name && d.convRead p ix r == none then none else some r.name
        | some g => if !g.isData || d.convRead p ix r == some g then none else some r.name
        | none => none
    | _ => none).getD .base

end Desc

/-- **The admission of `env` under `policy`**: its description, read once, where every check of
it passes, in order: the instruction check, the distinct Core names, the datatypes' values, Core's
datatypes, the conversion's dispatch, Core's blocks and the threaded heap's conditions;
else the first check's refusal, naming its declaration. -/
def admit (env : Env Unit) [base ≼ env] (policy : Policy) : Except Refusal Desc := do
  let d ← Desc.ofEnv env policy
  if let some r := d.refusal? env then throw r
  unless d.namesDistinct do
    throw (.nameClash ((firstDuplicate (d.nominals.map (·.1))).getD ""))
  unless d.witnessed do throw (.unwitnessed d.unwitnessedName)
  unless d.agrees env do throw (.datatypeDisagrees (d.disagreeingName env))
  unless d.dispatchAgrees env policy do throw (.dispatch (d.dispatchName env policy))
  let bs := ConvertSound.typeBlocks (CoreTypes.compile env Convert.representation)
  unless Covered bs do
    throw (.block (((firstDuplicate (blockNames bs)).orElse fun _ =>
      uncoveredFrom (blockNames bs) [] bs).getD ""))
  unless StagesSound.threadTarget env d policy do throw (StagesSound.threadRefusal env d policy)
  pure d

/-- The text of `env`'s refusal under `policy`, if the admission refuses it. -/
def admitText? (env : Env Unit) [base ≼ env] (policy : Policy) : Option String :=
  match admit env policy with
  | .ok _ => none
  | .error r => some r.text

end

end Strata.Dyn.Core.Ref
