/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Pivot.Elab
public import StrataDyn.Lower.Convert.Reading

set_option autoImplicit false

/-!
# The match: the pivot against the module

The elaboration is trusted for nothing: the pivot is compared with the module, field by field.  Of
each block: its label (once per region), its parameters (each value defined once, at its sort); of
each instruction, at its position, its result and sort, its operation's name and operands, its
regions (recursively, in order); of each terminator, its kind, operands, targets and edge operands.

What the pivot carries beyond the module's own names and operands, and the fold or the meaning
reads, is recomputed from the module and its tables, by the very functions the elaboration
uses, and compared: what each instruction is (`applyShape`, `itemShape`: an assertion's kind, an
assumption's form, a binder's freedom, the table's operation), what its site gives it
(`siteWith`: a callee as it is called, a cell's local, an initial value), the state variable's
slot a read reads at its bracket depth (`regionPlan`, `FnEnv.stateSlot`), a procedure's locals
and clause scope, a clause's operand and a definition's sort.  A capture is its slot by
construction (`Cap`); annotations, which the fold reads from the module, are not compared.
-/

namespace Strata.Dyn.Pivot

@[expose] public section

open Lambda Convert

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {α : Type}

deriving instance DecidableEq for Prim
deriving instance DecidableEq for SeqAt
deriving instance DecidableEq for Sig
deriving instance BEq for Lower.StateVar
deriving instance BEq for Defined
deriving instance BEq for Callee
deriving instance DecidableEq for Core.Constructor
deriving instance DecidableEq for Core.Field

/-- Where a region is read, for what its values are built from (`Prov`): its reading, and of a
loop invariant whether the source or the lowering states it. -/
structure ProvCtx where
  reading : Reading
  source : Bool := false
  lowering : Bool := false

/-- The match's state: the values bound so far, none twice, and the float literals held, refused
once the operands have been (`MatchState.done`). -/
structure MatchState where
  bound : Array Bool
  floats : Array Point := #[]
  /-- The labels of the region being matched seen so far, its graph's and its nested blocks'. -/
  seen : Std.HashSet Label := {}
  /-- Where the region being matched is read for its maps (`misread?`), if it is, and what each
  of its values matched so far is built from. -/
  reading : Option ProvCtx := none
  prov : Std.HashMap ValId Prov := {}

/-- The match. -/
abbrev MM := StateT MatchState M

/-- Refuse: the pivot is not the module's. -/
def mismatch {β : Type} (what : String) : MM β :=
  fail (.internal s!"the pivot does not match the module: {what}")

/-- Bind the value `v` of sort `t`, once, at the module's sort. -/
def bindOnce (E : FnEnv env α) (v : ValId) (t : Srt) : MM Unit := do
  if (← get).bound.getD v.id false then mismatch s!"%{v.id} is bound twice"
  unless E.sortV? v == some t do mismatch s!"%{v.id} is at another sort"
  modify fun st => { st with bound := st.bound.setIfInBounds v.id true }

/-- The value a position of `Γ` holds. -/
def valueAt (Γ : Scope) (i : Nat) : Option ValId :=
  (Γ[i]?).bind fun sl => match sl.src with
    | .value v => some v
    | _ => none

/-- Whether two constants are one. -/
def sameConst : Const → Const → Bool
  | .unit, .unit => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .str a, .str b => a == b
  | .float a, .float b => a.toBits == b.toBits
  | .func a, .func b => a == b
  | .ghost a, .ghost b => a == b
  | _, _ => false

/-- Whether two sites of one signature give the same. -/
def _root_.Strata.Dyn.Convert.Sig.Args.beq {β : Type} [BEq β] :
    {sig : Sig} → sig.Args env β → sig.Args env β → Bool
  | .values _, xs, ys => xs == ys
  | .cell _, (x, xs), (y, ys) => x == y && xs == ys
  | .callee _, (f, xs), (g, ys) => f == g && xs == ys
  | .read, a, b => a == b
  | .initial, a, b => a == b
  | .made, (x, τ, v), (y, σ, w) => x == y && τ == σ && v == w

/-- An operation without its signature, which it determines: two operations of one signature are
one exactly when their keys are. -/
inductive OpKey (env : Env Unit) where
  | varGet (v : Lower.StateVar env)
  | varSet (v : Lower.StateVar env)
  | prim (p : Σ n, Prim n)
  | mapConst
  | seqAt (s : SeqAt)
  | asserts (kind : Core.AssertKind)
  | assumes (why : Core.Justification)
  | chooses
  | initial (data : Name)
  | callState
  | atCall
  | cellNew
  | cellGet
  | cellSet
  | call (n : Nat)
  | ctor (name : Name) (n : Nat)
  | tester (c : Core.Constructor)
  | selector (f : Core.Field)
deriving BEq

/-- The key of an operation. -/
def _root_.Strata.Dyn.Convert.Op.key : {sig : Sig} → Op env sig → OpKey env
  | _, .varGet v => .varGet v
  | _, .varSet v => .varSet v
  | _, .prim p => .prim ⟨_, p⟩
  | _, .mapConst => .mapConst
  | _, .seqAt s => .seqAt s
  | _, .asserts kind => .asserts kind
  | _, .assumes why => .assumes why
  | _, .chooses => .chooses
  | _, .initial data => .initial data
  | _, .callState => .callState
  | _, .atCall => .atCall
  | _, .cellNew => .cellNew
  | _, .cellGet => .cellGet
  | _, .cellSet => .cellSet
  | _, .call n => .call n
  | _, .ctor name n => .ctor name n
  | _, .tester c => .tester c
  | _, .selector f => .selector f

/-- **Whether the pivot's operation `o` at its site `site` is the module's**, the values at its
positions as `valueOf` gives them: the operation `o'` the table gives the instruction, at the
site `site'` of the instruction's own operands. -/
def sameOpAt {n : Nat} {sig sig' : Sig} (valueOf : Nat → Option ValId) (o : Op env sig)
    (site : sig.Args env (Fin n)) (o' : Op env sig') (site' : sig'.Args env ValId) : Bool :=
  if h : sig = sig' then by
    subst h
    exact o.key == o'.key && Sig.Args.beq (Sig.Args.map (valueOf ·.val) site) (Sig.Args.map some site')
  else false

/-- Whether the condition `c` over `Γ` is the module's one operand of `args`. -/
def sameCond {Γ : Scope} (c : Var Γ .bool) (args : Array ValId) : Bool :=
  args.toList.map some == [valueAt Γ c.idx]

/-- What the module's instruction applying an operation is in a region, recomputed
(`applyShape`, `siteWith`): its operation's name, with its shape's data. -/
inductive Expect (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] (α : Type) where
  | quant (name : Name) (free : Bool) (regions : Array (Strata.Dyn.Region env α))
  | check (name : Name) (kind : Core.AssertKind) (args : Array ValId)
  | assume (name : Name) (form : Assume) (guard : Bool) (args : Array ValId)
  | read (name : Name) (v : Lower.StateVar env) (args : Array ValId)
  | cell (name : Name) (args : Array ValId)
  | op (name : Name) {sig : Sig} (o : Op env sig) (site : sig.Args env ValId)

/-- **An instruction's shape is its row's**: an assertion or assumption
classifies as that statement, a read as its variable's or cell's read, an operation shifts the
bracket depth as its row does. -/
def rowOK [Core.Target env] (E : FnEnv env α) {isig : InsnSig env} (r : InsnRef env isig) (n : Nat) : Shape env → Bool
  | .check kind => (E.T.classify r n).any fun ⟨_, o⟩ => o.key == .asserts kind
  | .assume _ _ => (E.T.classify r n).any fun ⟨_, o⟩ => (E.info r n).why.any (o.key == .assumes ·)
  | .read v => (E.T.classify r n).any fun ⟨_, o⟩ => o.key == .varGet v
  | .cell => (E.T.classify r n).any fun ⟨_, o⟩ => o.key == .cellGet
  | .op ⟨_, o⟩ => bracketOf r.name == (if o.key == .callState then 1 else if o.key == .atCall then -1 else 0)
  | .quant _ => true

/-- **What the instruction `ins` at `k` of the region's block `b` is**, as elaboration reads it. -/
def expect [Core.Target env] (E : FnEnv env α) (guards : Bool) (b : Block env α) (k : Nat) :
    Instruction env α → MM (Expect env α)
  | .apply _ res r ta args succs regions => do
    let shape ← applyShape E guards b k r args.size (!succs.isEmpty) (!regions.isEmpty)
    unless rowOK E r args.size shape do mismatch "an instruction's shape is not its row's"
    match shape with
    | .quant free => return .quant r.name free regions
    | .check kind => return .check r.name kind args
    | .assume form guard => return .assume r.name form guard args
    | .read v => return .read r.name v args
    | .cell => return .cell r.name args
    | .op ⟨_, o⟩ => return .op r.name o (← siteWith E pure res ta args o)
  | .const .. => mismatch "a literal for an operation"

/-! ## The refusals the match establishes -/

/-- The point of the first instruction of a block of the regions `rs`, at any depth, that `f`
picks, with what it picks. -/
def firstPoint? {β : Type} (f : Instruction env α → Option β) (rs : List (Strata.Dyn.Region env α)) :
    Option (Point × β) :=
  (Region.blocksList rs).findSome? fun b =>
    b.instrs.toList.zipIdx.findSome? fun (i, k) => (f i).map (⟨b.label, k⟩, ·)

/-- The operation an instruction applies, if it writes. -/
def writes? : Instruction env α → Option Name
  | @Instruction.apply _ _ _ _ isig r .. => if isig.effect = .writes then some r.name else none
  | .const .. => none

/-- No block of the regions `rs`, at any depth, has a code literal: a region of a contract or of
a loop invariant calls nothing and holds no code pointer. -/
def noCodeIn (rs : List (Strata.Dyn.Region env α)) : M Unit :=
  match firstPoint? Instruction.func? rs with
  | some (p, f) => located p.label p.count (fail (.codeInContract f))
  | none => pure ()

/-- Whether an instruction calls a code constant. -/
def isCall : Instruction env α → Bool
  | .apply _ _ r .. => r.name == (Base.callCode.ref (e := env)).name
  | .const .. => false

/-- **A binder's body is pure**: at any depth, triggers below it included, no code literal and no
write (a call is one). -/
def binderPure (regions : Array (Strata.Dyn.Region env α)) : M Unit :=
  match firstPoint? Instruction.func? regions[0]?.toList, firstPoint? writes? regions[0]?.toList with
  | some (p, f), _ => located p.label p.count (fail (.codeInBinder f))
  | none, some (p, op) => located p.label p.count (fail (.notExpression op))
  | none, none => pure ()

/-- The first call of the blocks `bs` as a binder's body reads them, the bodies of the binders
in them included and their triggers not: its point, its operation and its callee's value. -/
def firstCallIn : Nat → Array (Block env α) → Option (Point × Name × Option ValId)
  | 0, _ => none
  | fuel + 1, bs => bs.toList.findSome? fun b => b.instrs.toList.zipIdx.findSome? fun (i, k) =>
    match i with
    | .apply _ _ r _ args _ regions =>
      if isCall i then some (⟨b.label, k⟩, r.name, args[0]?)
      else if !regions.isEmpty && Core.logicalOwner r.name then
        (regions[0]?).bind (firstCallIn fuel ·.blocks)
      else none
    | .const .. => none

/-- Where the blocks `bs` read a code constant as a value, not as a callee they call: an instruction's
operand or a terminator's. -/
def codeRead? (E : FnEnv env α) (bs : List (Block env α)) : Option (Point × Name) :=
  let code (vs : List ValId) := vs.findSome? fun a => match E.constV? a with | some (.func f) => some f | _ => none
  bs.findSome? fun b => (b.instrs.toList.zipIdx.findSome? fun (i, k) => (code (match i with
      | .apply _ _ _ _ args _ _ => if isCall i then args.toList.drop 1 else args.toList
      | .const .. => [])).map (⟨b.label, k⟩, ·)) <|>
    (code (b.term.args.toList ++ b.term.succs.toList.flatMap (·.args.toList))).map (⟨b.label, b.instrs.size⟩, ·)

/-- **What a logical binder's regions must not have**: a call in its body as it is read, of a function with
a definition (`callInBinder`) or of another (`notExpression`); a code constant its triggers read as a value
(`codeAsValue`); then an impure body (`binderPure`). -/
def binderRefusals (E : FnEnv env α) (regions : Array (Strata.Dyn.Region env α)) : M Unit := do
  if let some (p, op, callee) := (regions[0]?).bind (firstCallIn E.fuel ·.blocks) then
    let defined := (callee.bind E.constV?).any fun | .func f => E.defined.contains f | _ => false
    located p.label p.count (fail (if defined then .callInBinder else .notExpression op))
  if let some (p, f) := codeRead? E (Region.blocksList (regions.toList.drop 1)) then
    located p.label p.count (fail (.codeAsValue f))
  binderPure regions

/-- The first edge of `blocks` into a block no later in the depth-first order (`Body.rpoLabels`)
that is no back edge of `back`: it closes a cycle with more than one entry, which no head dominates. -/
def entersTwice? (blocks : Array (Block env α)) (back : List (Point × Label)) : Option (Point × Label) :=
  let cut : Std.HashSet (Point × Label) := .ofList back
  let rank : Std.HashMap Label Nat :=
    (Body.rpoLabels blocks.toList).zipIdx.foldl (init := {}) fun m (l, i) => m.insert l i
  (Body.transfers blocks.toList).find? fun (u, l) =>
    !cut.contains (u, l) && match rank[u.label]?, rank[l]? with
      | some i, some j => decide (j ≤ i)
      | _, _ => false

/-- **What a function with a body must not have**, which the pivot cannot express: a code literal in
a contract or invariant region; a cycle no loop head dominates; an invariant in the entry or outside
a loop's head; a logical binder whose body calls or is impure (`binderRefusals`). -/
def procRefusals (E : FnEnv env α) : M Unit := do
  let fn := E.fn
  noCodeIn fn.contract.regions
  noCodeIn fn.invariantRegions
  let back := Body.backEdges fn.blocks.toList
  if let some (p, entry) := entersTwice? fn.blocks back then
    located p.label p.count (fail (.irreducible entry))
  let heads : Std.HashSet Label := .ofList (back.map (·.2))
  for (b, bi) in fn.blocks.zipIdx do
    if b.instrs.any (·.isLoopInvariant) && (bi == 0 || !heads.contains b.label) then
      located b.label 0 (fail (.headNotLoop b.label))
  for b in fn.allBlocks do
    for ins in b.instrs do
      if let .apply _ _ r _ _ _ regions := ins then
        if !regions.isEmpty && Core.logicalOwner r.name then binderRefusals E regions

/-! ### Maps of the state at the call and frozen maps -/

/-- What the operation `name` itself reads at bracket depth `depth`: a state variable (at the call
or after it, frozen as the policy says), a reference's address, or in a non-lowering invariant a cell. -/
def opReads (E : FnEnv env α) (P : ProvCtx) (name : Name) (depth : Nat) : Prov :=
  match E.getters[name]? with
  | some v => { atCall := depth > 0, fresh := depth == 0, frozen := E.policy.isFrozenVar v.name }
  | none =>
    if E.policy.objects.any (·.refCtor E.policy == name) then { fresh := true }
    else if P.reading == .invariant && !P.lowering && name == (Base.refGet.ref (e := env)).name then
      { frozen := true }
    else {}

/-- What the value `v` is built from, of those the region has read (`prov`): in a loop invariant
but the lowering's, a value from outside the region, but a literal, may be a frozen map. -/
def provAt (E : FnEnv env α) (P : ProvCtx) (prov : Std.HashMap ValId Prov) (v : ValId) : Prov :=
  match prov[v]? with
  | some p => p
  | none => if P.reading == .invariant && !P.lowering && (E.constV? v).isNone then { frozen := true } else {}

/-- How `r` takes its operand at `position`: a map read reads its first operand at its key; the
operations that only put a value into their result or take one out pass it on; every other
position observes its operand at every key. -/
def mapUseOf (E : FnEnv env α) {isig : InsnSig env} (r : InsnRef env isig) (position : Nat) : MapUse :=
  let name := r.name
  if name == Core.Vocab.mapSelect.name then if position == 0 then .readAt else .observed
  else if name == Core.Vocab.mapUpdate.name || name == Core.Vocab.seqUpdate.name then
    if position == 1 then .observed else .passed
  else if name == Core.Vocab.seqBuild.name || name == Core.Vocab.seqSelect.name ||
      name == Core.Vocab.atCall.name || E.policy.isMapConst name ||
      E.T.accessors.selectors.contains name || r.ctorAddr?.isSome then .passed
  else .observed

/-- **Why applying `r` to `args` would say what a map does not hold**, if it would: a map of the
state at the call or a frozen one lacks objects not yet made, so it is read only at a key (at the
call one built from that state, `atCallReadsFresh`; in a clause or the source's invariant none
built from a quantifier's index) or passed on; any other position observes it whole (`wholeMap`). -/
def misread? (E : FnEnv env α) (P : ProvCtx) (prov : Std.HashMap ValId Prov) {isig : InsnSig env}
    (r : InsnRef env isig) (typeArgs : TypeArgs env isig.scope) (args : Array ValId) : Option Reason := do
  let types ← isig.operandTypes? typeArgs args.size
  let nameOf (v : ValId) : Name := (E.fn.names[v.id]?).getD .base
  (List.range args.size).findSome? fun k => do
    let a ← args[k]?
    let p := provAt E P prov a
    guard ((((types[k]?).map fun t => holdsMapIn E.reach t.toRaw).getD false) && (p.atCall || p.frozen))
    match mapUseOf E r k with
    | .readAt =>
      let key ← args[1]?
      let kp := provAt E P prov key
      if p.atCall && kp.fresh then some (.atCallReadsFresh r.name (nameOf key))
      else if (P.reading == .requires || P.reading == .ensures || (P.reading == .invariant && P.source)) &&
          !kp.indices.isEmpty then some (.wholeMap r.name (nameOf a))
      else none
    | .passed => none
    | .observed => some (.wholeMap r.name (nameOf a))

/-- The index of the binder whose body is `br`: its entry's parameter. -/
def binderIndex (br : Strata.Dyn.Region env α) : List ValId := ((br.blocks[0]?).bind (·.params[0]?)).toList.map (·.id)

/-- What the values `m` are built from with the region `bs`'s entry's parameters built from `entry`. -/
def provEntry (bs : Array (Block env α)) (entry : List Prov) (m : Std.HashMap ValId Prov) :
    Std.HashMap ValId Prov :=
  ((((bs[0]?).map (·.params.toList)).getD []).zip entry).foldl (fun m (p, e) => m.insert p.id e) m

/-- **No map is misread by the instruction `ins`** at `k` of `b`, at bracket depth `d`, where
the region is read for its maps (`misread?`): its value built from its operands and what its
operation reads; a binder's body entered at an index built from every index (`provBinder`). -/
def provOf (E : FnEnv env α) (b : Block env α) (k d : Nat) : Instruction env α → MM Unit
  | .apply _ res r ta args _ regions => do
    let st ← get
    let some P := st.reading | pure ()
    if let some br := regions[0]? then
      set { st with prov := provEntry br.blocks [{ indices := binderIndex br }] (st.prov.insert res.id {}) }
    else
      if let some reason := misread? E P st.prov r ta args then located b.label k (fail reason)
      let p := args.foldl (fun p a => max p (provAt E P st.prov a)) (opReads E P r.name d)
      set { st with prov := st.prov.insert res.id p }
  | .const .. => pure ()

/-- Once its body is read, a binder's value is built from what the body returns and the conditions
that select a return, not from its own index. -/
def provBinder (E : FnEnv env α) : Instruction env α → MM Unit
  | .apply _ res _ _ _ _ regions => modify fun st => match st.reading, regions[0]? with
    | some P, some br =>
      let join (p : Prov) (as : Array ValId) := as.foldl (fun p a => max p (provAt E P st.prov a)) p
      let p := br.blocks.foldl (init := {}) fun p b => b.term.succs.foldl (init := join p b.term.args) fun p t =>
        if t.label == .exit then join p t.args else p
      { st with prov := st.prov.insert res.id { p with indices := p.indices.removeAll (binderIndex br) } }
    | _, _ => st
  | .const .. => pure ()

/-- What the edge `t` of the region `bs` passes to its target's parameters, where the region is
read for its maps: what its arguments are built from, joined over the target's edges. -/
def provEdge (E : FnEnv env α) (bs : Array (Block env α)) (index : Std.HashMap Label Nat)
    (t : Target.Raw) : MM Unit :=
  modify fun st => match st.reading, (index[t.label]?).bind (bs[·]?) with
    | some P, some tb =>
      let join m (pa : ValDecl env × ValId) := m.insert pa.1.id (max ((m[pa.1.id]?).getD {}) (provAt E P m pa.2))
      { st with prov := (tb.params.zip t.args).foldl join st.prov }
    | _, _ => st

/-- The region `bs` read for its maps at `P`, from no value read (`provEntry`). -/
def readFor (P : ProvCtx) (bs : Array (Block env α)) (entry : List Prov) : MM Unit :=
  modify fun st => { st with reading := some P, prov := provEntry bs entry {} }

/-! ### Operands and literals, specification rows, typed forms -/

/-- Why the value `v` is no operand, if it is not: a literal Core has no value of (`Lit.of`: a
float, a code constant, a ghost), or a cell, a local of its contents. -/
def operandReason (E : FnEnv env α) (v : ValId) : Option Reason :=
  match E.constV? v with
  | some k => match Lit.of k with
    | .ok _ => none
    | .error r => some r
  | none => if E.isCell v then some (.cellAsValue ((E.fn.names[v.id]?).getD .base)) else none

/-- **The values `vs` are operands** (`operandReason`), at the point `k` of the block `label`. -/
def operandsOK (E : FnEnv env α) (label : Label) (k : Nat) (vs : List ValId) : M Unit :=
  match vs.findSome? (operandReason E) with
  | some r => located label k (fail r)
  | none => pure ()

/-- **Whether an operation reads as a specification**: every operation but a call, a choice and
an effect (a state variable's or a cell's write, a cell's making); an assertion, an assumption and
a read of a state variable or a cell are the region's own `check`, `assume` and `read`. -/
def specReadable {sig : Sig} (o : Op env sig) : Bool :=
  match o.key with
  | .call _ | .chooses | .varSet _ | .cellSet | .cellNew | .asserts _ | .assumes _ => false
  -- A state variable's or a cell's read in a region is the region's own `read`.
  | .varGet _ | .cellGet => false
  | _ => true

/-- Whether an operation at its site calls a function with a definition. -/
def definedCall {sig : Sig} {β : Type} (o : Op env sig) (site : sig.Args env β) : Bool :=
  match sig, o, site with
  | _, .call _, (.defined .., _) => true
  | _, _, _ => false

/-- Whether a sort has no type variable. -/
def ground (τ : Srt) : Bool := τ.freeVars.isEmpty

/-- Every operator and free variable of the expression annotated at a ground sort, `Bool.Not` at
its one instance, and every binder written at one. -/
def annotated : Expr → Bool
  | .op _ f ty => ty.any ground && (f.name != "Bool.Not" || ty == some (.arrow .bool .bool))
  | .fvar _ _ ty => ty.any ground
  | .const .. | .bvar .. => true
  | .abs _ _ ty e => ty.any ground && annotated e
  | .quant _ _ _ ty tr e => ty.any ground && annotated tr && annotated e
  | .app _ f a | .eq _ f a => annotated f && annotated a
  | .ite _ c t f => annotated c && annotated t && annotated f

/-- Whether `e`, annotated, type checks at `τ`. -/
def typedAt (e : Expr) (τ : Srt) : Bool := LExpr.typeCheck [] e == some τ && annotated e

/-- **The form an operation emits type checks** at its site's operands (`operandVars`, at `sortAt`), its
result at the ground sort `τ`, every part it states included; an initial value closed, a state write's operand
at its variable's sort, a cell's making's contents' type and operand at its result's, a sole constructor's
selector's operand at its datatype. -/
def opTypedAt {sig : Sig} {n : Nat} (sortAt : Nat → Srt) (o : Op env sig)
    (site : sig.Args env (Fin n)) (τ : Srt) : Bool :=
  let xs := operandVars sortAt site
  let sited := match sig, o, site with
    | _, .initial _, e => e.freeVars.isEmpty
    | _, .varSet v, xs => sortAt xs[0] == coreType v.type
    | _, .cellNew, (_, τ', v) => coreType τ' == τ && sortAt v == τ
    | _, .selector f, xs => !(f.ctor.siblings.toList.filter (· != f.ctor.name)).isEmpty ||
      sortAt xs[0] == .tcons (CoreTypes.typeName f.ctor.datatype) []
    | _, _, _ => true
  ground τ && sited && match o.emit τ xs with
    | .value e => typedAt e τ
    | .guarded g e => typedAt e τ && typedAt g.holds .bool && (g.others.getD []).all (typedAt · .bool)
    | .applied domain e => typedAt e τ && domain.all (typedAt ·.2 .bool)
    | .stated _ c => typedAt c .bool && τ == coreType (Base.Unit : TypeExpr env)
    | .unit | .effect _ => τ == coreType (Base.Unit : TypeExpr env)
    | _ => true

/-- A defined call's operands and result have its definition's sorts, at the sorts `sortAt` gives. -/
def definedSorts {sig : Sig} {n : Nat} (sortAt : Nat → Srt) (site : sig.Args env (Fin n)) (τ : Srt) : Bool :=
  match sig, site with
  | .callee _, (.defined _ dd, xs) => xs.toList.map (sortAt ·.val) == dd.ins && dd.ret == τ
  | _, _ => true

/-- The values `Γ`'s slots hold, at the slots' sorts, by their locals; built once per procedure. -/
def cellIndex (E : FnEnv env α) (Γ : Scope) : Std.HashMap String (List (Srt × ValId)) :=
  Γ.foldr (init := {}) fun sl m => match sl.src with
    | .value v => m.insert (E.local v) ((sl.sort, v) :: m.getD (E.local v) [])
    | _ => m

/-- Each value `holders` gives a cell read's or write's cell (`cellIndex`'s, read only at a cell operation) is a
cell, no code constant, of the sort read, `τ`, or written, at the sorts `sortAt` gives. -/
def cellSorted (E : FnEnv env α) (holders : String → List (Srt × ValId)) {n : Nat} (sortAt : Nat → Srt) :
    {sig : Sig} → Op env sig → sig.Args env (Fin n) → Srt → Bool
  | _, .cellGet, (x, _), τ => held x τ
  | _, .cellSet, (x, xs), _ => held x (sortAt xs[0])
  | _, _, _, _ => true
where held x τ := (holders x).all fun (s, v) => s == τ && !((E.constV? v).any (· matches .func _)) && E.isCell v

/-- **A literal binding is held**: Core has a value of it, of the binding's sort `τ`; a code
constant never is (its tombstone is), and a float is refused, where it is read if it is, else at
the end of the match (`MatchState.done`). -/
def litHeld (label : Label) (k : Nat) (c : Const) (τ : Srt) : MM Unit :=
  match c, Lit.of c with
  | _, .ok l => unless typedAt (l.expr (env := env)) τ do
      located label k (fail (.internal "a literal is not of its binding's sort"))
  | .func _, _ => mismatch "a code literal held"
  | .float _, _ => modify fun st => { st with floats := st.floats.push ⟨label, k⟩ }
  | _, .error r => located label k (fail r)

/-- **The end of a match**: no float literal held. -/
def MatchState.done : MM Unit := do
  if let some p := (← get).floats[0]? then located p.label p.count (fail .floatLiteral)

/-- The match run from no value bound, ending with `MatchState.done`. -/
def runMatch (E : FnEnv env α) (act : MM Unit) : M Unit :=
  StateT.run' (s := { bound := Array.replicate E.fn.names.size false }) (do act; MatchState.done)

/-- The labels of a graph's blocks, by their position. -/
def Graph.labels {s : Srt} : {G : Array Iface} → Graph env s G → Array Label → Array Label
  | _, .nil, acc => acc
  | _, .snoc rest l _ _, acc => (rest.labels acc).push l

/-- A block's parameters `formals` are the module block's `b`'s, each bound once at its sort. -/
def matchFormals (E : FnEnv env α) (formals : Scope) (b : Block env α) : MM Unit := do
  unless formals.length == b.params.size do mismatch "a block has other parameters"
  for (sl, p) in formals.zip b.params.toList do
    unless sl.src == .value p.id && sl.sort == E.sortOf p.type do mismatch "a block has another parameter"
    bindOnce E p.id sl.sort

/-- No capture of the interface's `caps` is a code constant: a callee is read off the module,
never captured; checked once the region's reads are, which refuse a code constant read as a
value where it is read. -/
def capsOK (E : FnEnv env α) (caps : Scope) : MM Unit :=
  unless caps.all (fun sl => match sl.src with
      | .value v => !((E.constV? v).any (· matches .func _))
      | _ => true) do mismatch "a code constant is captured"

/-- The position `i` of a scope of `n` slots as its distance from the scope's end, which later
bindings leave as it is. -/
def endKey (n i : Nat) : Nat := n - 1 - i

/-- The conditions a block has checked, by `endKey` in a scope of `n` slots, after `rhs`. -/
def Rhs.checkedAfter {Γ : Scope} (n : Nat) (checked : Std.HashSet Nat) : Rhs env Γ → Std.HashSet Nat
  | .check _ _ c => checked.insert (endKey n c.idx)
  | _ => checked

/-- **A region's captures are exactly values it reads**: each value among `caps`
is used in the module region `r`, at any depth. -/
def capsRead (caps : Scope) (r : Strata.Dyn.Region env α) : MM Unit := do
  let used : Std.HashSet ValId := (Block.withNestedList r.blocks.toList).foldl (fun s b => b.uses.foldl (·.insert ·) s) {}
  unless caps.all (fun sl => match sl.src with | .value v => used.contains v | _ => true) do
    mismatch "a region captures a value it does not read"

/-- **The values an interface `I` holds live**: its captures and its formals, none of them one of
its captures. -/
def liveOf (I : Iface) : MM (Std.TreeSet Nat) := do
  let caps : Std.TreeSet Nat := I.caps.foldl (init := ∅) fun t sl => match sl.src with
    | .value v => t.insert v.id
    | _ => t
  I.formals.foldlM (init := caps) fun t sl => match sl.src with
    | .value v => if caps.contains v.id then mismatch "a block's parameter is one of its captures"
      else pure (t.insert v.id)
    | _ => pure t

/-- The label `l` seen once in the region. -/
def markSeen (l : Label) : MM Unit := do
  if (← get).seen.contains l then mismatch "a label of a region is not unique"
  modify fun st => { st with seen := st.seen.insert l }

/-- The bracket depth after the instructions `is` from depth `d`, and whether each `core.atCall`
closes an open one. -/
def depthAfter (d : Nat) (is : Array (Instruction env α)) : Nat × Bool :=
  is.foldl (init := (d, true)) fun (d, ok) i => match i with
    | .apply _ _ r .. =>
      let δ := bracketOf r.name
      (if δ > 0 then d + 1 else if δ < 0 then d - 1 else d, ok && (δ ≥ 0 || d > 0))
    | .const .. => (d, ok)

/-- **The bracket depths of a region are its own**, entered at `inherited`: on the blocks `reach`
marks, every `core.atCall` closes an open reading, each edge's target is entered at the depth after
its source, a binder's region leaves at `inherited`. -/
def depthsOK (rc : RCtx) (inherited : Nat) (bs : Array (Block env α))
    (index : Std.HashMap Label Nat) (ds : Array Nat) (reach : Array Bool) : Bool :=
  ds.size == bs.size && reach.size == bs.size && ds[0]? == some inherited && reach[0]? == some true &&
    (bs.zipIdx.all fun (b, i) => !reach.getD i false || (
      let (d', ok) := depthAfter (ds.getD i 0) b.instrs
      ok && b.term.succs.all fun t =>
        if t.label == Label.exit then !rc.nested || d' == inherited
        else match index[t.label]? with
          | some j => (bs[j]?).any (·.label == t.label) && reach.getD j false && ds.getD j 0 == d'
          | none => false))

/-- A module region as the match reads it: its blocks, each label's position, the bracket depth
each block is entered at (`regionPlan`), and where it is. -/
structure View (env : Env Unit) [base ≼ env] (α : Type) where
  bs : Array (Block env α)
  index : Std.HashMap Label Nat
  depthIn : Array Nat
  rc : RCtx
  /-- How many edges enter each block (`incoming`). -/
  incoming : Array Nat

/-- The module block of the label `l`, and the depth it is entered at. -/
def View.block (V : View env α) (l : Label) : MM (Block env α × Nat) :=
  match V.index[l]? with
  | some i => match V.bs[i]? with
    | some b => if b.label == l then pure (b, V.depthIn.getD i 0) else mismatch "a block of another label"
    | none => mismatch "a block of no label"
  | none => mismatch "a block of no label"

mutual

/-- **A region is the module's region `bs`**, read at `rc` and entered at bracket depth `depth0`: the same
blocks, each once by its label, the entry first, each its module block's. Total: structural on the pivot. -/
def matchRegion [Core.Target env] (E : FnEnv env α) (rc : RCtx) (depth0 : Nat) {s : Srt}
    {I : Iface} : Region env s I → Array (Block env α) → MM Unit
  | .mk graph label entry, bs => do
    let (index, _, depthIn, reach) ← (regionPlan rc bs depth0 : M _)
    unless index.size == bs.size do mismatch "a label of a region is not unique"
    unless bs.all (·.label != Label.exit) do mismatch "a region's block is labelled as its exit"
    unless depthsOK rc depth0 bs index depthIn reach do mismatch "a bracket depth is not the region's"
    let labels := graph.labels #[]
    unless bs[0]?.map (·.label) == some label do mismatch "a region has another entry"
    let V : View env α := { bs, index, depthIn, rc, incoming := incoming bs index }
    let outer := (← get).seen
    modify fun st => { st with seen := {} }
    markSeen label
    let (b, d) ← V.block label
    matchFormals E I.formals b
    matchBody E V labels b 0 d (← liveOf I) {} I.scope.length entry
    matchGraph E V labels graph
    capsOK E I.caps
    unless (← get).seen.size == bs.size do mismatch "a region has other blocks"
    modify fun st => { st with seen := outer }

/-- Each block of a graph is its module block's, found by its label, each label once: the last
first, so each after the blocks whose edges enter it; the captures once every body is matched. -/
def matchGraph [Core.Target env] (E : FnEnv env α) {s : Srt} (V : View env α)
    (labels : Array Label) : {G : Array Iface} → Graph env s G → MM Unit
  | _, .nil => pure ()
  | _, .snoc rest l I body => do
    markSeen l
    if (V.index[l]?).any (V.incoming.getD · 0 == 1) then mismatch "a block one edge enters is in the graph"
    let (b, d) ← V.block l
    matchFormals E I.formals b
    matchBody E V labels b 0 d (← liveOf I) {} I.scope.length body
    matchGraph E V labels rest
    capsOK E I.caps

/-- **A block's body from its `k`th instruction on is the module block `b`'s**, at bracket
depth `depth`, the values `live` in its scope: each instruction's result, none of them, its sort
and what it is, then its terminator. -/
def matchBody [Core.Target env] (E : FnEnv env α) {G : Array Iface} {s : Srt} (V : View env α)
    (labels : Array Label) (b : Block env α) (k depth : Nat) (live : Std.TreeSet Nat)
    (checked : Std.HashSet Nat) (n : Nat) : {Γ : Scope} → Body env G s Γ → MM Unit
  | _, .bind v t rhs rest => do
    let some ins := b.instrs[k]? | mismatch "a block has more instructions"
    unless ins.result.id == v && !live.contains v.id do mismatch "an instruction defines another value"
    bindOnce E v t
    provOf E b k depth ins
    matchRhs E V b k depth t rhs ins
    provBinder E ins
    -- A restated assumption restates a check earlier in the block.
    match rhs with
    | .assume _ (.restated _) c | .guard _ (.restated _) c =>
      unless checked.contains (endKey n c.idx) do mismatch "a restated assumption of no check before it"
    | _ => pure ()
    let depth' := match ins with
      | .apply _ _ r .. => (depth + bracketOf r.name).toNat
      | .const .. => depth
    matchBody E V labels b (k + 1) depth' (live.insert v.id) (rhs.checkedAfter n checked) (n + 1) rest
  | _, .skip rest => do
    let some (.const _ res c) := b.instrs[k]? | mismatch "a tombstone of no literal"
    unless tombstone E res.id c && !live.contains res.id.id do
      mismatch "a tombstone of a literal Core holds or reads"
    matchBody E V labels b (k + 1) depth live checked n rest
  | _, .exit x => do
    unless k == b.instrs.size do mismatch "a block has fewer instructions"
    (operandsOK E b.label b.instrs.size
      (b.term.args.toList ++ b.term.succs.toList.flatMap (·.args.toList)) : M _)
    matchExit E V labels b depth live n x

/-- **A block's exit is `b`'s terminator**, at the bracket depth `depth` past its instructions. -/
def matchExit [Core.Target env] (E : FnEnv env α) {G : Array Iface} {s : Srt} (V : View env α)
    (labels : Array Label) (b : Block env α) (depth : Nat) (live : Std.TreeSet Nat) (n : Nat)
    {Γ : Scope} : Exit env G s Γ → MM Unit
  | .jump a => match b.term.plain? with
    | some (.jump t) => matchArm E V labels depth live n a t
    | _ => mismatch "another terminator"
  | .branch c yes no => match b.term.plain? with
    | some (.branch c' t f) => do
      unless valueAt Γ c.idx == some c' do mismatch "another branch condition"
      matchArm E V labels depth live n yes t
      matchArm E V labels depth live n no f
    | _ => mismatch "another terminator"
  | .unreachable => match b.term.plain? with
    | some .unreachable => pure ()
    | _ => mismatch "another terminator"

/-- **An arm is the module's edge `t`**, at bracket depth `depth`: a return of its value, an edge
to the graph's block of its label, or the block one edge enters, matched where it is written. -/
def matchArm [Core.Target env] (E : FnEnv env α) {G : Array Iface} {s : Srt} (V : View env α)
    (labels : Array Label) (depth : Nat) (live : Std.TreeSet Nat) (n : Nat) {Γ : Scope} :
    Arm env G s Γ → Target.Raw → MM Unit
  | .ret v, t =>
    unless t.label == Label.exit && t.args.toList.map some == [valueAt Γ v.idx] do mismatch "another return"
  | .go e, t => do
    unless labels[e.target.val]? == some t.label && t.args.toList.map some == e.args.idxs.map (valueAt Γ) do
      mismatch "another edge"
    provEdge E V.bs V.index t
  | .nest label formals args body, t => do
    unless t.label == label && t.args.toList.map some == args.idxs.map (valueAt Γ) do
      mismatch "another nested edge"
    markSeen label
    unless (V.index[label]?).any (V.incoming.getD · 0 == 1) do
      mismatch "a nested block more than one edge enters"
    let (bt, dt) ← V.block label
    unless dt == depth do mismatch "a nested block entered at another depth"
    provEdge E V.bs V.index t
    matchFormals E formals bt
    let live ← formals.foldlM (init := live) fun t sl => match sl.src with
      | .value v => if t.contains v.id then mismatch "a nested block's parameter is live" else pure (t.insert v.id)
      | _ => pure t
    matchBody E V labels bt 0 dt live {} (n + formals.length) body

/-- **An instruction is the module's `ins`**, at `k` of `b` at bracket depth `depth`: what it is,
recomputed (`expect`), its operation's name, its operands, its regions. -/
def matchRhs [Core.Target env] (E : FnEnv env α) (V : View env α) (b : Block env α)
    (k depth : Nat) (t : Srt) {Γ : Scope} : Rhs env Γ → Instruction env α → MM Unit
  | .lit c, ins => match ins with
    | .const _ _ c' => do
      unless sameConst c c' do mismatch "another literal"
      litHeld (env := env) b.label k c t
    | .apply .. => mismatch "another instruction"
  | .check name kind c, ins => do
    let .check name' kind' args ← expect E V.rc.guards b k ins | mismatch "another instruction"
    (operandsOK E b.label k args.toList : M _)
    unless name == name' && kind == kind' && sameCond c args && t == coreType (Base.Unit : TypeExpr env) do
      mismatch "another assertion"
  | rhs@(.assume name form c), ins | rhs@(.guard name form c), ins => do
    let .assume name' form' g args ← expect E V.rc.guards b k ins | mismatch "another instruction"
    (operandsOK E b.label k args.toList : M _)
    unless name == name' && form == form' && g == (rhs matches .guard ..) && sameCond c args &&
        t == coreType (Base.Unit : TypeExpr env) do
      mismatch "another assumption"
  | .read name x, ins => do
    unless Γ.sortAt x.val == t do mismatch "a read at another sort"
    match ← expect E V.rc.guards b k ins with
    | .read name' v args =>
      unless name == name' && args.isEmpty && Γ[x.val]? == some (E.stateSlot v depth) do
        mismatch "another state read"
    | .cell name' args =>
      if depth != 0 then located b.label k (fail (.cellAtCall name'))
      unless name == name' && args.toList.map some == [valueAt Γ x.val] && args.all E.isCell do
        mismatch "another cell read"
    | _ => mismatch "another instruction"
  | .op name o site, ins => do
    let .op name' o' site' ← expect E V.rc.guards b k ins | mismatch "another instruction"
    if depth != 0 && o'.key matches .cellNew | .cellGet | .cellSet then located b.label k (fail (.cellAtCall name'))
    if !(specReadable o' || !V.rc.spec && definedCall o' site') then
      located b.label k (fail (.notExpression name'))
    (operandsOK E b.label k (Sig.Args.operands site') : M _)
    unless name == name' && sameOpAt (valueAt Γ) o site o' site' do mismatch "another operation"
    unless opTypedAt Γ.sortAt o site t && definedSorts Γ.sortAt site t &&
        cellSorted E ((cellIndex E Γ).getD · []) Γ.sortAt o site t do
      mismatch "an operation's form does not type check"
  | .quant name free _ sort caps body _ triggers, ins => do
    let .quant name' free' regions ← expect E V.rc.guards b k ins | mismatch "another instruction"
    unless name == name' && free == free' && indexSort name' == some sort && t == .bool do
      mismatch "another binder"
    let some br := regions[0]? | mismatch "a binder without a body"
    capsRead caps br
    matchRegion E { V.rc with nested := true, spec := true } depth body br.blocks
    matchTriggers E { V.rc with nested := true, spec := false, guards := false } depth triggers
      (regions.extract 1).toList

/-- A binder's triggers are the module's regions after its body, in order. -/
def matchTriggers [Core.Target env] (E : FnEnv env α) (rc : RCtx) (depth : Nat) {sort : Srt}
    {Γ : Scope} : Triggers env sort Γ → List (Strata.Dyn.Region env α) → MM Unit
  | .nil, [] => pure ()
  | .cons _ _ caps r _ rest, m :: ms => do
    capsRead caps m
    matchRegion E rc depth r m.blocks
    matchTriggers E rc depth rest ms
  | _, _ => mismatch "other triggers"

end

/-- The region reading of a body's loop invariants and binders, and of a definition. -/
def topRC : RCtx := { inEnsures := false, nested := false }

/-- The value a local of `Λa` holds, by position. -/
def valueIn (Λa : Array Slot) (i : Nat) : Option ValId :=
  (Λa[i]?).bind fun sl => match sl.src with
    | .value v => some v
    | _ => none

/-- The sort of the local of `Λa` at a position, `Scope.sortAt` of an array. -/
def sortIn (Λa : Array Slot) (i : Nat) : Srt := ((Λa[i]?).map (·.sort)).getD .bool

/-- `f` at each of `xs`, the first at the position `k`, in order. -/
def forFrom {β : Type} (f : Nat → β → MM Unit) : Nat → List β → MM Unit
  | _, [] => pure ()
  | k, x :: xs => do f k x; forFrom f (k + 1) xs

/-- **A loop invariant leading a procedure's block is the module block `b`'s instruction at
`k`**, its result unused, its region read for its maps as its supplier states it. -/
def matchHead [Core.Target env] (E : FnEnv env α) {Λ : Scope} (b : Block env α) (k : Nat)
    (h : Head env Λ) : MM Unit := do
  let some ins := b.instrs[k]? | mismatch "a loop invariant is lost"
  bindOnce E ins.result.id ((E.sortV? ins.result.id).getD .bool)
  let .apply _ res r _ _ _ regions := ins | mismatch "a loop invariant elsewhere"
  let .head ← (itemShape E ins : M _) | mismatch "a loop invariant after another instruction"
  let some region := regions[0]? | mismatch "a loop invariant without a region"
  unless h.pos == k && h.result == res.id && h.name == r.name do mismatch "a loop invariant elsewhere"
  if E.isUsed res.id then mismatch "a loop invariant's result is used"
  capsRead h.caps region
  let supplier := E.supplier ins.info
  readFor { reading := .invariant, source := supplier == .source, lowering := supplier == .lowering }
    region.blocks []
  matchRegion E topRC 0 h.region region.blocks

/-- **A command of a procedure's block is the module block `b`'s instruction at `k`**, at its local's sort
in `Λa` (a literal's by `litSort`, a cell's by `cells`): a literal or its tombstone, an operation, a binder. -/
def matchCmd [Core.Target env] (E : FnEnv env α) {Λ : Scope} (Λa : Array Slot) (litSort : Std.HashMap ValId Srt)
    (cells : Std.HashMap String (List (Srt × ValId))) (b : Block env α) (k : Nat) : Cmd env Λ → MM Unit
  | .skip pos => do
    let some (.const _ res c) := b.instrs[k]? | mismatch "a tombstone of no literal"
    unless pos == k && tombstone E res.id c do mismatch "a tombstone of a literal Core holds or reads"
  | .lit pos v c => do
    let some (.const _ res c') := b.instrs[k]? | mismatch "another command"
    let some sort := litSort[v]? | mismatch "a literal of no local"
    bindOnce E res.id sort
    unless pos == k && v == res.id && sameConst c c' do mismatch "another literal"
    litHeld (env := env) b.label k c sort
  | .op pos dst name o site => do
    let some ins := b.instrs[k]? | mismatch "another command"
    let sort := sortIn Λa dst.val
    bindOnce E ins.result.id sort
    let .apply _ res r ta args _ _ := ins | mismatch "another command"
    let .op ⟨_, o'⟩ ← (itemShape E ins : M _) | mismatch "another command"
    let site' ← (siteWith E pure res ta args o' : M _)
    (operandsOK E b.label k (Sig.Args.operands site') : M _)
    unless pos == k && valueIn Λa dst.val == some res.id && name == r.name &&
        sameOpAt (valueIn Λa) o site o' site' do mismatch "another command"
    unless opTypedAt (sortIn Λa) o site sort && definedSorts (sortIn Λa) site sort &&
        cellSorted E (cells.getD · []) (sortIn Λa) o site sort do
      mismatch "an operation's form does not type check"
  | .quant pos dst name free _ isort caps body _ triggers => do
    let some ins := b.instrs[k]? | mismatch "another command"
    bindOnce E ins.result.id (sortIn Λa dst.val)
    let .apply _ res r _ _ _ regions := ins | mismatch "another command"
    let .quant free' ← (itemShape E ins : M _) | mismatch "another command"
    unless pos == k && valueIn Λa dst.val == some res.id && name == r.name && free == free' &&
        indexSort name == some isort && sortIn Λa dst.val == .bool do mismatch "another binder"
    let some br := regions[0]? | mismatch "a binder without a body"
    capsRead caps br
    readFor { reading := .body } br.blocks [{ indices := binderIndex br }]
    matchRegion E { topRC with nested := true } 0 body br.blocks
    matchTriggers E { topRC with nested := true, spec := false, guards := false } 0 triggers
      (regions.extract 1).toList

/-- **A function's values have their declarations' sorts and cells**: no parameter is a cell, and a
result is one exactly where its instruction makes one. -/
def valuesOK (E : FnEnv env α) : Bool :=
  E.fn.defs.all (fun v => E.isCell v.id || E.sortV? v.id == some (coreType v.type)) &&
    E.fn.params.all (!E.isCell ·.id) && E.fn.allBlocks.all (fun b => b.params.all (!E.isCell ·.id) &&
      b.instrs.all fun i => E.isCell i.result.id == (cellType i).isSome)

/-- **A procedure is its function**: its locals and clause scope as the elaboration makes them, its
values' sorts and cells as declared, its clauses in order, and each block's invariants then commands. -/
def matchProc [Core.Target env] (E : FnEnv env α) (p : Proc env) : M Unit :=
    runMatch E do
  let fn := E.fn
  let Λa := p.Λ.toArray
  let Ωa := p.Ω.toArray
  (procRefusals E : M _)
  unless p.name == fn.name do mismatch "another function"
  unless p.Λ == (← (procLocals E : M _)) && p.Λ.all (ground ·.sort) do mismatch "other locals"
  unless p.Ω == clauseScope E do mismatch "another clause scope"
  unless valuesOK E do mismatch "a value's sort or cell is not its declaration's"
  let locals := Λa.filterMap fun sl => match sl.src with
    | .value v => some (E.local v)
    | _ => none
  unless (Std.HashSet.ofArray locals).size == locals.size do mismatch "two values share a local"
  let litSort : Std.HashMap ValId Srt :=
    Λa.foldl (fun m sl => match sl.src with | .value v => m.insert v sl.sort | _ => m) {}
  let cells := cellIndex E p.Λ
  for d in fn.params do bindOnce E d.id ((E.sortV? d.id).getD .bool)
  let clauses (isEnsures : Bool) (ps : Array (PClause env p.Ω)) (cs : Array (Clause env α)) :
      MM Unit := do
    unless ps.size == cs.size do mismatch "other clauses"
    let operand : List (Option Src) := if isEnsures then [some .result] else []
    for (pc, c) in ps.zip cs do
      unless pc.free == c.free && pc.message == c.message do mismatch "another clause"
      unless pc.args.idxs.map (fun j => (Ωa[j]?).map (·.src)) == operand do
        mismatch "a clause entered with another operand"
      unless isEnsures || pc.I.caps.all (·.src matches .value _ | .state _ false) do
        mismatch "a requires clause captures an old value or the result"
      readFor { reading := if isEnsures then .ensures else .requires } c.region.blocks
        (if isEnsures then [{ fresh := true }] else [])
      matchRegion E { inEnsures := isEnsures, nested := false } 0 pc.region c.region.blocks
  clauses false p.requires fn.contract.requires
  clauses true p.ensures fn.contract.ensures
  unless p.n == fn.blocks.size do mismatch "other blocks"
  for h : bi in [:p.n] do
    let bp := p.blocks[bi]
    let some b := fn.blocks[bi]? | mismatch "other blocks"
    unless bp.label == b.label do mismatch "a block has another label"
    unless b.instrs.size == bp.heads.size + bp.cmds.size do mismatch "a block has other commands"
    forFrom (matchHead E b) 0 bp.heads.toList
    forFrom (matchCmd E Λa litSort cells b) bp.heads.size bp.cmds.toList
    let label (t : Fin p.n) : Label := p.blocks[t].label
    (operandsOK E b.label b.instrs.size
      (b.term.args.toList ++ b.term.succs.toList.flatMap (·.args.toList)) : M _)
    match bp.term, b.term.plain? with
    | .ret x, some (.jump t) =>
      unless t.label == Label.exit && t.args.toList.map some == [valueIn Λa x.val] &&
          sortIn Λa x.val == coreType fn.retType do mismatch "another return"
    | .goto t, some (.jump k) => unless k.label == label t && k.args.isEmpty do mismatch "another jump"
    | .branch c t f, some (.branch c' kt kf) =>
      unless valueIn Λa c.val == some c' && kt.label == label t && kf.label == label f &&
          kt.args.isEmpty && kf.args.isEmpty do mismatch "another branch"
    | .unreachable, some .unreachable => pure ()
    | _, _ => mismatch "another terminator"

/-- **A definition is its function's body**, at its result's sort. -/
def matchDef [Core.Target env] (E : FnEnv env α) (d : Def env) : M Unit :=
  runMatch E do
    unless d.name == E.fn.name do mismatch "another function"
    unless d.ret == E.sortOf E.fn.retType do mismatch "another result sort"
    unless valuesOK E do mismatch "a value's sort or cell is not its declaration's"
    matchRegion E { topRC with spec := false, guards := false } 0 d.body E.fn.blocks

end

end Strata.Dyn.Pivot
