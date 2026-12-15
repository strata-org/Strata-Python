/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Fragment
public import StrataDyn.Build.Typed
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Building fragments

A fragment (`StrataDyn/Lower/Fragment.lean`) is written in the builder a front end emits a
function in (`StrataDyn/Build.lean`), at the annotation `Unit`, `BuildM env Unit` (`build`), or,
for an owner the table lowers itself, at the annotation its instructions keep (`buildAt`), with the
typed emitters (`StrataDyn/Build/Typed.lean`): an instruction's emitter takes typed
values and targets, so Lean checks its operands and infers its type arguments, `let%` names a
result after its binder, and a block is a `BlockRef` opened with `Emit.startBlock`.  This module
adds the one thing an open graph needs that a function does not: an entry that takes the
operation's operands and exits that are labels no block carries.

* `Fragment.build operands exits body` builds the fragment of an operation whose operand types
  and exits' payloads are written out.  `body` is a `fun` of the operands and then the exits,
  each bound by name at its type (`OfVals`, `OfTargets`), so a body of the wrong arity does not
  elaborate, and an exit is left by a transfer to its target, the payload bound with
  `Target.bind`.
* `Fragment.buildVariadic` is `build` for a variadic operation, whose trailing operands are an
  array; `Fragment.buildRaw` is for an operation whose signature is data, as a policy's table
  reads it, and gives `body` untyped operands and exits.
* `Fragment.sameOp` is the fragment of an operation the target declares under the same shape.
* `Fragment.enter` opens the entry and binds the operands and exits, in any monad that emits.

An instruction known only when the lowering runs, by an `InsnRef` looked up in the target, is
applied with `Build.emitApply`, its checked type arguments given as
`(typeArgs := .given (.ofTypeArgs targs))`.

This module is apart from the fragment's data because the typed layer makes `vals[` a token
where `Strata.Dyn` is open, and `lower` and `demote` index locals of that name.
-/

namespace Strata.Dyn

public section

/-- A `β` given a value of each type of `ts`, curried: `Val env t₁ → … → Val env tₙ → β`.  It is
how the body of an open graph takes its operands, so a body is a `fun` that binds each by name,
at its type, and a body of the wrong arity does not elaborate. -/
@[expose] def OfVals (env : Env Unit) (β : Type) : List (TypeExpr env) → Type
  | [] => β
  | t :: ts => Val env t → OfVals env β ts

/-- A `β` given a target for each payload of `pss`, curried:
`Target env ps₁ → … → Target env psₙ → β`.  It is how the body of an open graph takes its exits,
after its operands.  `β` is not the last argument, so that the type a body's `do` block is
elaborated at, `OfTargets env (m Unit) []`, does not read as a monad applied to a type. -/
@[expose] def OfTargets (env : Env Unit) (β : Type) : List (List (TypeExpr env)) → Type
  | [] => β
  | ps :: pss => Target env ps → OfTargets env β pss

/-- `k` at the values `vs`. -/
def OfVals.apply {env : Env Unit} {β : Type} :
    {ts : List (TypeExpr env)} → OfVals env β ts → Vals env ts → β
  | [], k, .nil => k
  | _ :: _, k, .cons v vs => OfVals.apply (k v) vs

/-- `k` curried, the inverse of `OfVals.apply`: given a value of each type of `ts` in turn, `k`
of them all. -/
def OfVals.curry {env : Env Unit} {β : Type} :
    {ts : List (TypeExpr env)} → (Vals env ts → β) → OfVals env β ts
  | [], k => k .nil
  | _ :: _, k => fun v => OfVals.curry fun vs => k (.cons v vs)

namespace Fragment

variable {env : Env Unit} {β : Type}

/-- The stem of an operand.  It is never printed: an operand is the value it is bound to where
the graph lands. -/
private def operandStem : Name := .str .base "a"

/-- A fresh label per payload of `pss`, and `k` at the targets at them, binding nothing. -/
private def exitTargets {α : Type} : (pss : List (List (TypeExpr env))) → OfTargets env β pss →
    BuildM env α (Array Label × β)
  | [], k => pure (#[], k)
  | ps :: pss, k => do
    let l ← Emit.freshLabel ps (some "exit")
    let (ls, r) ← exitTargets pss (k l.goto)
    return (#[l.label] ++ ls, r)

/-- Open the entry block of an open graph, taking `params`, and run `body` in it at fresh exits
with the payloads `exits`; the exits' labels.  The exits are allocated by the builder, so no
block of `body` can carry one. -/
private def enterWith {α : Type} {m : Type → Type} [Monad m] [MonadBuild env α m]
    (params : Array (ValDecl env)) (exits : List (List (TypeExpr env)))
    (body : OfTargets env (m Unit) exits) : m (Array Label) := do
  let (labels, emit) ← liftBuild (exitTargets exits body)
  liftBuild (do Build.Raw.startBlock (← Build.Raw.freshLabel "entry") params)
  emit
  return labels

/-- Emit an open graph: fresh operands of the types `operands`, the entry block taking them,
and `body` in it, given the operands and then the exits, each a target that takes the exit's
payload.  `body` must finish every block it opens.  The result is the exits' labels.  It runs in
any monad that emits. -/
def enter {α : Type} {m : Type → Type} [Monad m] [MonadBuild env α m] (operands : List (TypeExpr env))
    (exits : List (List (TypeExpr env)))
    (body : OfVals env (OfTargets env (m Unit) exits) operands) : m (Array Label) := do
  let (params, vals) ← liftBuild (Emit.freshVals operandStem operands)
  enterWith params exits (body.apply vals)

/-- The fragment whose blocks `graph` emits, annotated `info` where it says nothing else, and
whose exits are the labels it returns.  Fails on a misuse of the builder, or if an instruction
of the result has successors. -/
private def ofBuilderAt {α : Type} (info : α) (approximate : Bool)
    (graph : BuildM env α (Array Label)) : Except Error (ShapedAt env α) := do
  let g ← emitted info "the fragment" graph
  shaped? ⟨g.blocks, g.value, g.names, approximate⟩

/-- `ofBuilderAt` at the annotation `Unit`. -/
private def ofBuilder (approximate : Bool) (graph : BuildM env Unit (Array Label)) :
    Except Error (Shaped env) :=
  ofBuilderAt () approximate graph

/-- `build` at the annotation `α`, each instruction annotated `info` unless it says otherwise:
a fragment some of whose instructions stand for the instructions of a region, which keep their
own (`Lower.Table.region`, `applyFunction`). -/
def buildAt {α : Type} (info : α) (operands : List (TypeExpr env))
    (exits : List (List (TypeExpr env)))
    (body : OfVals env (OfTargets env (BuildM env α Unit) exits) operands)
    (approximate : Bool := false) : Except Error (ShapedAt env α) :=
  ofBuilderAt info approximate (enter operands exits body)

/-- Build the fragment of an operation that takes `operands` and leaves by `exits`, each exit
given as its payload's types: exit `0` delivers the result of an operation that returns one,
and the others the successors' payloads.  `body` binds the operands and then the exits by name,

```lean
Fragment.build [CorePy.Value, Base.String] [[CorePy.Value], [CorePy.Value]]
  fun obj key ok err => do
    …
    Base.branch found (ok.bind item) (err.bind exc)
```

starts in the open entry block and must finish every block it opens.  Fails on a misuse of the
builder, or if an instruction of the result has successors.  `approximate` marks a gap. -/
def build (operands : List (TypeExpr env)) (exits : List (List (TypeExpr env)))
    (body : OfVals env (OfTargets env (BuildM env Unit Unit) exits) operands)
    (approximate : Bool := false) : Except Error (Shaped env) :=
  buildAt () operands exits body approximate

/-- Inline `fn`, a function without regions in its body that is not recursive into itself, at
`args` in the open block, its instructions keeping their annotations: its blocks after fresh
labels, its values fresh but its parameters, which are `args`, and each return a jump to a new
block, open on return, taking what `result` makes of the value returned, given the instructions
of the returning block, placed, at the end of which it is emitted.  Fails if `fn` does not take
`args.size` operands or does not return `resultType`, or returns other than by a jump; that each
argument has its parameter's type is the recheck's of what the caller builds.  Each instruction,
placed, is emitted by `emit`, which may close the open block and open another. -/
def applyFunctionWith [base ≼ env] {α : Type} (fn : Func env α) (args : Array ValId)
    (resultType T : TypeExpr env)
    (result : Array (Instruction env α) → ValId → BuildM env α (Val env T))
    (emit : Instruction env α → BuildM env α Unit := fun i => discard (Build.emit i.result i)) :
    BuildM env α (Val env T) := do
  unless fn.params.size == args.size && fn.retType == resultType do
    Build.error "the applied function does not match its application"
  let mut values : Std.HashMap ValId ValId := {}
  for (param, arg) in fn.params.zip args do values := values.insert param.id arg
  for d in fn.defs do
    unless values.contains d.id do
      let fresh ← Build.freshVal (fn.names[d.id.id]?.getD (.str .base "applied")) d.type
      values := values.insert d.id fresh.id
  let mut labels : Array (Label × Label) := #[]
  for b in fn.allBlocks do
    labels := labels.push (b.label, ← Build.Raw.freshLabel "applied")
  let join ← Emit.freshLabel [T]
  let p := Placement.ofBindings (fun v => (values[v]?).getD v) labels
    #[(Label.exit, ⟨join.label, #[]⟩)]
  let graph : Fragment env α := { blocks := fn.blocks, exits := #[Label.exit], names := fn.names }
  let blocks := graph.place p id
  let some entry := blocks[0]? | Build.error "the applied function has no entry"; return ⟨⟨0⟩⟩
  let finish (b : Block env α) : BuildM env α Unit := do
    match b.term with
    | .apply info r _ #[] #[⟨l, #[v]⟩] #[] =>
      if l == join.label && r.name == (Base.jump.ref (e := env)).name then
        Emit.jump (join.goto.bind (← result b.instrs v)) (some info)
      else if l == join.label then Build.error "a return of the applied function is not a jump"
      else Build.finishBlock b.term
    | t =>
      if t.succs.any (·.label == join.label) then
        Build.error "a return of the applied function is not a jump"
      else Build.finishBlock t
  for i in entry.instrs do emit i
  finish entry
  for b in blocks.extract 1 do
    Build.Raw.startBlock b.label b.params
    for i in b.instrs do emit i
    finish b
  Emit.startBlock₁ join

/-- `applyFunctionWith`, the block open on return taking the value returned. -/
def applyFunction [base ≼ env] {α : Type} (fn : Func env α) (args : Array ValId)
    (resultType : TypeExpr env)
    (emit : Instruction env α → BuildM env α Unit := fun i => discard (Build.emit i.result i)) :
    BuildM env α (Val env resultType) :=
  applyFunctionWith fn args resultType resultType (fun _ v => pure ⟨v⟩) emit

/-- `build`, for a variadic operation applied to `count` operands of type `rest` after its
fixed `operands`: `body` takes them as an array, after the fixed ones. -/
def buildVariadic (operands : List (TypeExpr env)) (rest : TypeExpr env) (count : Nat)
    (exits : List (List (TypeExpr env)))
    (body : OfVals env (Array (Val env rest) → OfTargets env (BuildM env Unit Unit) exits)
      operands)
    (approximate : Bool := false) : Except Error (Shaped env) :=
  ofBuilder approximate do
    let (params, vals) ← Emit.freshVals operandStem operands
    let more ← (Array.replicate count rest).mapM (Build.freshVal operandStem)
    enterWith (params ++ more) exits (body.apply vals (more.map (Val.ofId rest ·.id)))

/-- `buildAt`, for an operation whose signature is data, as a policy's table reads it, or whose
operands are as many as its regions read of the function around it: `body` is given every
operand and every exit, untyped, and Lean checks neither their number nor their types. -/
def buildRawAt {α : Type} (info : α) (operands : Array (TypeExpr env)) (exits : Nat)
    (body : Array ValId → Array Label → BuildM env α Unit) (approximate : Bool := false) :
    Except Error (ShapedAt env α) :=
  ofBuilderAt info approximate do
    let params ← operands.mapM (Build.freshVal operandStem)
    let labels ← (Array.replicate exits ()).mapM fun _ => Build.Raw.freshLabel "exit"
    Build.Raw.startBlock (← Build.Raw.freshLabel "entry") params
    body (params.map (·.id)) labels
    return labels

/-- `buildRawAt` at the annotation `Unit`. -/
def buildRaw (operands : Array (TypeExpr env)) (exits : Nat)
    (body : Array ValId → Array Label → BuildM env Unit Unit) (approximate : Bool := false) :
    Except Error (Shaped env) :=
  buildRawAt () operands exits body approximate

/-- The fragment of the operation `name` of `env` at `typeArgs`, applied to `argc` operands:
the application, then a transfer to exit `0` with the result when the operation returns one,
and each successor sent to the next exit, delivering the operation's payload.  Fails when
`name` is not an operation, the type arguments do not fit, the operand count is wrong, or the
operation returns a value and has successors, since then no fragment of Core's shape applies
it. -/
def sameOp [base ≼ env] (name : Name) (typeArgs : Array (TypeArg env)) (argc : Nat) :
    Except Error (Shaped env) := do
  let some (.insn (isig := isig) r) := env.get? name
    | throw (.notOperation name)
  let targs ← match TypeArgs.check? isig.scope typeArgs with
    | .ok targs => pure targs
    | .error _ => throw (.typeArgs name)
  let some operands := isig.operandTypes? targs argc
    | throw (.operandCount name argc)
  match isig.returnType.map (·.instantiate targs) with
  | some type =>
    unless isig.succs.isEmpty do
      throw (.resultAndSuccessors name)
    ofBuilder false do
      let params ← operands.mapM (Build.freshVal operandStem)
      enterWith params [[type]] fun exit => do
        let result ← Build.emitApply (.str .base "r") type r (params.map (·.id))
          (typeArgs := .given (.ofTypeArgs targs))
        Base.jump (exit.bind (.ofId type result))
  | none =>
    buildRaw operands isig.succs.size fun args exits =>
      Build.terminate r args (exits.map (Build.Raw.goto ·)) (typeArgs := .given (.ofTypeArgs targs))

end Fragment

end

end Strata.Dyn
