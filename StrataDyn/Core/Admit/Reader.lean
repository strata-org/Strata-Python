/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Core.Admit.Desc
public import StrataDyn.Core.Admit.Refusal
public import StrataDyn.Core.Heap
public import StrataDyn.Exec.Link
public import StrataDyn.Lower.Convert.Reach

set_option autoImplicit false

/-!
# Reading the description of a generated environment

`Desc.ofEnv env policy` reads the description of the generated part of `env`, the Core-shaped
environment `#dyn_core_env` generated under `policy` (`StrataDyn/Core/Env.lean`): its datatypes
beyond the base's, in order, each with its constructors' fields' tags; the policy's state
variables (`Core.Policy.stateVars`), the counter among them, and its object types; and each
generated operation by the name the policy gives it, with what it is.  It refuses, naming the
declaration, a mutual group, a datatype the base or the vocabulary names other than the base's
`Unit` and `Except` (a primitive refined into a datatype), a datatype with parameters, a field
whose tag is not plain below its datatype's head, a type without a tag, and a state variable that
holds a map keyed by what may hold a float, at any depth of datatypes' fields, whose keys Dyn and
Core compare differently (`Convert.holdsFloatKeyIn`).

The instruction check (`Desc.refusal?`) says that every instruction of an environment is one of
the machine's four, an instruction of Core's vocabulary or its ancestors, or a generated operation
whose row has a rule (`Desc.shape?`) at the instruction's declared shape (`Desc.declShape`): a
constant map at every value type, by its signature's form (`Desc.mapConstSig`).

The kernel does not reduce an environment (its type handles reach their raw forms through
`Array.mapM`), so the check is evaluated.  It looks up each instruction among the generated
operations, so it is quadratic in their number.
-/

namespace Strata.Dyn.Core.Ref

open Exec

public section

namespace Desc

/-- The tag of a closed raw type, at the heads `head`, as linking computes it (`Exec.codeWith`). -/
@[expose] def tagWith (head : Name → Option Nat) (r : TypeExpr.Raw) : Option Ty :=
  r.fold (fun _ => none) (appCodeWith head) listOf

/-- The generated datatypes of `env`, those beyond the base's, in order: each the one member of its
group.  A group whose member the base or the vocabulary names is the base's `Unit` or `Except`,
which are not generated; any other is a primitive refined into a datatype, refused. -/
def datatypesOf (env : Env Unit) : Except Refusal (List (Env.Datatype env)) :=
  env.entries.toList.filterMapM fun
    | .data g =>
      let n := g.first.decl.name
      if g.members.size ≠ 1 then throw (.mutualGroup n)
      else if n = Base.Unit.name ∨ n = Base.Except.name then pure none
      else if (Ref.head n).isSome then throw (.primitiveAsDatatype n)
      else pure (some g.first)
    | _ => pure none

/-- **The description of the generated part of `env` under `p`.** -/
def ofEnv (env : Env Unit) (p : Policy) : Except Refusal Desc := do
  let dts ← datatypesOf env
  for dt in dts do
    unless dt.decl.params.isEmpty do throw (Refusal.parameters dt.decl.name)
  for e in env.entries.toList do
    if let .type r := e then
      if (Ref.head r.name).isNone then throw (Refusal.noTag (nameStr r.name))
  let names := dts.map (·.decl.name)
  let head := headOf names
  let tag (what : String) (r : TypeExpr.Raw) : Except Refusal Ty :=
    match tagWith head r with
    | some t => pure t
    | none => throw (.noTag what)
  let datas ← dts.zipIdx.mapM fun (dt, i) => do
    let ctors ← dt.ctors.toList.mapM fun c => do
      let fields ← c.args.toList.mapM fun a => do
        let t ← tag s!"{nameStr c.name}.{a.name}" a.type.toRaw
        unless plainBelow (i + firstHead) t do throw (.fieldNotPlain dt.decl.name a.name)
        pure (a.name, t)
      pure ({ name := c.name, fields } : Ctor)
    pure ({ name := dt.decl.name, ctors } : Data)
  let globals := p.stateVars.toList
  let vars ← globals.mapM fun g => do
    pure ({ name := g.name, tag := ← tag g.name g.type, frozen := p.isFrozenVar g.name } : Var)
  let varIdx (g : Policy.Global) : Except Refusal Nat :=
    match globals.findIdx? (·.name == g.name) with
    | some x => pure x
    | none => throw (.noTag g.name)
  let counter ← p.counter?.mapM varIdx
  let objects ← p.objects.toList.mapM fun o => do
    let some ref := names.findIdx? (· == p.targetName o.name) | throw (.noTag o.name)
    pure ({ ref, fields := ← o.fields.toList.mapM fun f => varIdx (o.fieldVar p f) } : Object)
  let dataOps := datas.zipIdx.flatMap fun (dt, i) =>
    (dt.ctors.zipIdx.flatMap fun (c, j) =>
      let last := Policy.lastComponent c.name
      [(c.name, Gen.ctor i j), (p.testerName last, .tester i j)] ++
        c.fields.zipIdx.map fun (f, k) => (p.selectorName last f.1, .selector i j k)) ++
    (dt.name.caseName, .case i) ::
      if dt.ctors.any (·.fields.isEmpty) then
        [(p.initialName (Policy.lastComponent dt.name), Gen.initial i)]
      else []
  let varOps := globals.zipIdx.flatMap fun (g, x) =>
    [(p.varGetName g, Gen.varGet x), (p.varSetName g, .varSet x)]
  let heapOps := p.objects.toList.zipIdx.flatMap fun (o, oi) =>
    (p.heapOpName o .new, Gen.heapNew oi) :: o.fields.toList.zipIdx.flatMap fun (f, fi) =>
      [(p.heapOpName o (.get f), .heapGet oi fi), (p.heapOpName o (.set f), .heapSet oi fi)]
  -- Dyn's and Core's key equality agree but at a key that may hold a float.
  let reach := Convert.Reach.of env
  if let some g := p.stateVars.find? (Convert.holdsFloatKeyIn reach ·.type) then
    throw (.floatKey g.name)
  let constOps ← p.mapKeys.toList.mapM fun k => do
    let some n := p.mapConstName? k | throw (.noTag "a map key type with arguments")
    pure (n, Gen.mapConst (← tag (nameStr n) k))
  pure { datas, vars, counter, objects, ops := dataOps ++ varOps ++ heapOps ++ constOps }

/-! ## The check -/

/-- Whether `n` is an instruction of Core's vocabulary or its ancestors. -/
@[expose] def isVocabInsn (n : Name) : Bool := Vocab.env.get? n matches some (.insn _)

variable {env : Env Unit}

/-- The shape of a parameterless instruction as its signature declares it, its tags at the heads
`head`: its operands', its result's and its successors' payloads'; none for a variadic or a
region, which no generated instruction has. -/
@[expose] def declShape (head : Name → Option Nat) (isig : InsnSig env) : Option Shape :=
  if isig.typeParams.isEmpty && isig.variadic.isNone && isig.regions.isEmpty then
    let tags : Option (List Ty × Option Ty × List (List Ty)) := do
      let args ← isig.argTypes.toList.mapM fun a => tagWith head a.type.toRaw
      let ret ← match isig.returnType with
        | some t => (tagWith head t.toRaw).map some
        | none => some none
      let succs ← isig.succs.toList.mapM fun s => s.type.toList.mapM fun a => tagWith head a.val.toRaw
      pure (args, ret, succs)
    tags.map fun (args, ret, succs) => ⟨args, none, ret, succs, []⟩
  else none

/-- Whether a constant map's signature is `[v] (value : v) : Map K v`, with `K` of the tag `key`. -/
@[expose] def mapConstSig (head : Name → Option Nat) (key : Ty) (isig : InsnSig env) : Bool :=
  isig.typeParams.size == 1 && isig.variadic.isNone && isig.regions.isEmpty && isig.succs.isEmpty &&
    match (isig.argTypes.toList.map (·.type.toRaw) : List TypeExpr.Raw),
        (isig.returnType.map (·.toRaw) : Option TypeExpr.Raw) with
    | [TypeExpr.Raw.var 0], some (TypeExpr.Raw.app m #[k, TypeExpr.Raw.var 0]) =>
      m == Vocab.Map.name && tagWith head k == some key
    | _, _ => false

variable (d : Desc)

/-- What is wrong with the instruction `n` of signature `isig` under `d`, if anything: it is
generated, but its row has no rule (`shape?`), or its rule's shape is not its signature's. -/
@[expose] def refusalOfGen (n : Name) (isig : InsnSig env) (g : Gen) : Option Refusal :=
  match g with
  | .mapConst key => if mapConstSig d.head key isig then none else some (.signature n)
  | g =>
    match d.shape? g with
    | none => some (.noRule n)
    | some s => if declShape d.head isig = some s then none else some (.signature n)

/-- **What is wrong with `env` under `d`**, its first instruction that is none of the machine's
four, of Core's vocabulary or generated with a rule at its declared shape. -/
@[expose] def refusal? (env : Env Unit) : Option Refusal :=
  env.entries.toList.findSome? fun
    | .insn (isig := isig) r =>
      if (indexIn ([] : List (Name × Unit)) r.name).isSome then none
      else match d.ops.lookup r.name with
        | some g => d.refusalOfGen r.name isig g
        | none => if isVocabInsn r.name then none else some (.unclassified r.name)
    | _ => none

end Desc

end

end Strata.Dyn.Core.Ref
