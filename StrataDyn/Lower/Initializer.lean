/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Build.Straight
public import StrataDyn.Core.Heap
public import StrataDyn.Demote
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The two defaults of a type: an initial value, and a placeholder

A Core program needs a value of a type in two places, for two purposes, which are kept apart.

* An *initial value* is observable: what a new object's field and a state variable first hold
  (`Core.Policy.initializer`, `StrataDyn/Core/Heap.lean`), and a datatype's `initial` operation.
  It is an `Initializer`, an action of the builder over literals, constructors, constant maps and
  empty sequences.  A reference type has none: an object's reference is made by an allocation,
  never by a default.  The generated world's rules choose a state variable's first value by a
  case split of their own (`StrataDyn/Core/Env.lean`); the two are not shown to agree: for a
  global of type `base.Except(e, a)` this one gives `base.error`, and the generator has no
  rule.
* A *placeholder* is a value no run reads (`Core.placeholders`): what a demoted cell holds before
  the first edge into its block writes it (`StrataDyn/Demote.lean`), and what a run gives a
  local of the conversion to Core declared ahead of its definition
  (`StrataDyn/Lower/Convert.lean`).  It is a literal or a constructor applied to placeholders
  (`Demote.Default`), so that computing it cannot fault, and a reference type has one: its
  constructor at address `0`, which no run reads; so a pass that refuses a module making a
  reference from an address decides that before demotion adds these.
-/

namespace Strata.Dyn

public section

/-- The default value of a type, as an action of the builder (`StrataDyn/Build.lean`), if the
type has one.  The action runs in one open block (`Build.straight`): it may emit
instructions without successors or regions, and must neither close the block nor open another.
`Initializer.ofEnv` is the one every environment has. -/
abbrev Initializer (env : Env Unit) := TypeExpr env → Option (BuildM env Unit ValId)

namespace Initializer

/-- The checked type the raw `raw` stands for, if it is a type of `env`. -/
private def typeOf? (env : Env Unit) (raw : TypeExpr.Raw) : Option (TypeExpr env) :=
  match TypeArg.check? env #[] raw with
  | some ⟨.type, t⟩ => some t
  | _ => none

/-- The nullary constructor of the datatype `name` of `env`, if it has one. -/
private def nullaryCtor? (env : Env Unit) (name : Name) : Option Name := do
  let m ← env.entries.findSome? fun
    | .data g => g.members.find? (·.decl.name == name)
    | _ => none
  let c ← m.ctors.find? (·.args.isEmpty)
  return c.name

/-- The stem of an initializer's values. -/
private def stem : Name := .str .base "init"

/-- The default value of the type `raw` names: `0`, `false`, `()`, `""` and `0.0` for the base's
primitives, `base.error[e, a](init e)` for `base.Except(e, a)`, and the first nullary constructor
of a datatype; none otherwise. -/
private def ofRaw (env : Env Unit) [base ≼ env] : TypeExpr.Raw → Option (BuildM env Unit ValId)
  | raw@(.app h args) => do
    let t ← typeOf? env raw
    if h = Base.Int.name then return Build.emitConst stem (.int 0)
    else if h = Base.Bool.name then return Build.emitConst stem (.bool false)
    else if h = Base.Unit.name then return Build.emitConst stem .unit
    else if h = Base.String.name then return Build.emitConst stem (.str "")
    else if h = Base.Float64.name then return Build.emitConst stem (.float 0.0)
    else if h = Base.Except.name then
      match _hm : args.toList with
      | [e, a] => do
        let errT ← typeOf? env e
        let okT ← typeOf? env a
        let initErr ← ofRaw env e
        return do
          let v ← initErr
          Build.emitApply stem t Base.Except.error.ref #[v] (typeArgs := ta[errT, okT])
      | _ => none
    else
      let ctor ← nullaryCtor? env h
      let some (.insn (isig := isig) r) := env.get? ctor | none
      guard r.ctorAddr?.isSome
      let targs ← args.mapM (TypeArg.check? env #[])
      let .ok targs := TypeArgs.check? isig.scope targs | none
      return Build.emitApply stem t r #[] (typeArgs := .given (.ofTypeArgs targs))
  | _ => none
termination_by raw => sizeOf raw
decreasing_by
  have hmem : e ∈ args := by simp [Array.mem_def, _hm]
  have hlt := Array.sizeOf_lt_of_mem hmem
  simp only [namedPattern, TypeExpr.Raw.app.sizeOf_spec, gt_iff_lt]
  omega

/-- The initializer every environment has: the base's primitives, `base.Except` by its error, and
datatypes by a nullary constructor (`core.Value` by `core.exceptional`, say). -/
def ofEnv (env : Env Unit) [base ≼ env] : Initializer env := fun t => ofRaw env t.toRaw

end Initializer

/-- The initial value of a type under `policy`: what a new object's field and a state variable
first hold.  The empty sequence, the constant map of the value type's initial value if the
policy's constant map of the key's name is at that key, and otherwise what every environment has
(`Initializer.ofEnv`). -/
def Core.Policy.initializer (policy : Core.Policy) (env : Env Unit) [base ≼ env]
    [Core.Vocab.env ≼ env] : Initializer env := fun t =>
  let stem : Name := .str .base "init"
  (t.toRaw.fold (β := TypeExpr.Raw × Option (BuildM env Unit ValId)) (fun i => (.var i, none))
    (fun h args =>
      let raw : TypeExpr.Raw := .app h (args.map (·.1))
      (raw,
        if h == Core.Vocab.Map.name then
          match args with
          | #[(key, _), (value, some initial)] => do
            -- The name keeps only the key's last component, which another key type may share.
            let (type, const) ← (Build.op env (← policy.mapConstName? key) #[value]).toOption
            guard (type.toRaw == raw)
            some do const stem #[← initial]
          | _ => none
        else if h == Base.Sequence.name then
          (Build.emitter env Core.Vocab.seqEmpty.name (args.map (·.1))).toOption.map (· stem #[])
        else
          match TypeArg.check? env #[] raw with
          | some ⟨.type, t⟩ => Initializer.ofEnv env t
          | _ => none))
    (fun elems => (.list (elems.map (·.1)), none))).2

/-- How deep a placeholder (`Core.placeholders`) may nest constructors: a type whose only
placeholders are deeper has none. -/
def Core.placeholderDepth : Nat := 8

/-- A placeholder of `τ`, a value no run reads, at most `fuel` constructors deep: a literal Core
can write (every literal but a float) for a type that has one, and for a datatype its first
constructor without fields, else its first constructor whose fields all have placeholders,
applied to them (`Demote.Default.ctor?`), such as the first constructor of `base.Except` whose
field's type has one, or a reference type's constructor at address `0`.  A type with neither,
such as an opaque type or a map, has none. -/
private def placeholder {env : Env Unit} [base ≼ env] :
    Nat → TypeExpr env → Option (Demote.Default env)
  | 0, _ => none
  | fuel + 1, τ => coreLiteral τ <|> do
    let .app head args := τ.toRaw | none
    let (group, i) ← env.dataOf? head
    let d ← group.members[i]?
    let typeArgs ← args.mapM (TypeArg.check? env #[])
    let byArity := d.ctors.filter (·.args.isEmpty) ++ d.ctors.filter (!·.args.isEmpty)
    byArity.findSome? fun c => do
      let some (.insn (isig := isig) r) := env.get? c.name | none
      let .ok targs := TypeArgs.check? isig.scope typeArgs | none
      let tys ← isig.operandTypes? targs isig.argTypes.size
      let fields ← tys.toList.mapM fun t => (t, ·) <$> placeholder fuel t
      Demote.Default.ctor? r targs fields
where
  /-- The literal of `τ`, if Core has a form for it: a float has none. -/
  coreLiteral (τ : TypeExpr env) : Option (Demote.Default env) :=
    match Demote.Defaults.literals τ with
    | some (.const (.float _)) => none
    | d => d

/-- The placeholders of a Core-shaped environment (`placeholder`, at most
`Core.placeholderDepth` constructors deep): demotion's defaults, and what a run gives a local
declared ahead. -/
def Core.placeholders {env : Env Unit} [base ≼ env] : Demote.Defaults env :=
  placeholder Core.placeholderDepth

end

end Strata.Dyn
