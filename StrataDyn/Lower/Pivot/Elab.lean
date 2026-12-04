/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Pivot
public import StrataDyn.Lower.Convert.Defaults
public import StrataDyn.Lower.Convert.Reach
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The typed elaboration of a module into the pivot

One pass per block.  A region's blocks are ordered by a depth-first search from its entry
(successors first), its bracket depths read forward once (`regionPlan`), and each block built once,
its captures from its own uses and its successors' captures, built before it.  Nothing is searched
for: the graph is the region's own blocks, every lookup a hash map or an array.

Nothing of it is trusted: what an instruction is (`applyShape`), the bracket depths (`regionPlan`)
and what a site gives (`siteWith`) the match recomputes from the module and compares.
-/

namespace Strata.Dyn.Pivot

@[expose] public section

open Lambda Convert

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {α : Type}

instance : Inhabited Convert.Error := ⟨{ function := .base, reason := .internal "" }⟩

/-- How an operation moves the bracket of the state at the call: `core.callState` opens it,
`core.atCall` closes it. -/
def bracketOf (name : Name) : Int :=
  if name == Core.Vocab.callState.name then 1
  else if name == Core.Vocab.atCall.name then -1 else 0

/-- What the module's operation of a name and operand count is, read once (`Tables.classify`). -/
structure OpInfo (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] where
  kind : Option Core.AssertKind
  why : Option Core.Justification
  getter : Option (Lower.StateVar env)
  op : Option (Σ sig, Op env sig)
  typed : Bool

/-- What the operation `r` applied to `n` operands is, by the tables `T`, the state variables'
reads `getters` and the policy. -/
def opInfo [Core.Target env] (T : Tables env) (getters : Std.HashMap Name (Lower.StateVar env))
    {isig : InsnSig env} (r : InsnRef env isig) (n : Nat) : OpInfo env :=
  { kind := Core.AssertKind.of? r.name, why := Core.Justification.of? r.name
    getter := getters[r.name]?, op := T.classify r n
    typed := typedByOperands (Core.Target.policy env) r && !unexecutable.contains r.name }

/-- What elaborating, matching and folding a function reads, fixed over it. -/
structure FnEnv (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] (α : Type) where
  fn : Func env α
  T : Tables env
  policy : Core.Policy
  init : Initializer env
  /-- By value id: its Core sort (a cell's, its contents'), its literal. -/
  sorts : Array (Option Srt)
  consts : Array (Option Const)
  defined : Std.HashMap Name Defined
  externs : Std.HashSet Name
  vars : Lower.StateUse env
  getters : Std.HashMap Name (Lower.StateVar env)
  taken : Array (Lower.StateVar env × Bool)
  /-- The names of the state variables the function takes `inout`. -/
  inout : Std.HashSet String := {}
  cells : Array Bool := #[]
  /-- The Core local of each value of the body, by its id (`valueName`, once per value). -/
  names : Array String := #[]
  /-- The values some instruction or terminator uses. -/
  used : Std.HashSet ValId := {}
  /-- The unit's Core value. -/
  unit : Expr := boolLit false
  /-- Who states the loop invariant an annotation is of. -/
  supplier : α → Core.Supplier := fun _ => .source
  /-- What a value of each datatype may hold, the environment's. -/
  reach : Reach := {}
  /-- A bound on the depth of every recursion over the function's regions: each reads an
  instruction, a block or a region of the function, at any depth, on the way down. -/
  fuel : Nat := 0

@[inline] def FnEnv.sortV? (E : FnEnv env α) (v : ValId) : Option Srt := (E.sorts[v.id]?).join
@[inline] def FnEnv.constV? (E : FnEnv env α) (v : ValId) : Option Const := (E.consts[v.id]?).join
@[inline] def FnEnv.isCell (E : FnEnv env α) (v : ValId) : Bool := E.cells.getD v.id false
@[inline] def FnEnv.isUsed (E : FnEnv env α) (v : ValId) : Bool := E.used.contains v

/-- The Core sort of a type of the module. -/
@[inline] def FnEnv.sortOf (_ : FnEnv env α) (t : TypeExpr env) : Srt := coreType t

/-- What the operation `r` applied to `n` operands is, by the policy's tables. -/
def FnEnv.info [Core.Target env] (E : FnEnv env α) {isig : InsnSig env} (r : InsnRef env isig)
    (n : Nat) : OpInfo env :=
  opInfo E.T E.getters r n

/-- The Core local of the value `v`. -/
def FnEnv.local (E : FnEnv env α) (v : ValId) : String :=
  match E.names[v.id]? with
  | some n => if n.isEmpty then valueName ((E.fn.names[v.id]?).getD .base) else n
  | none => valueName ((E.fn.names[v.id]?).getD .base)

/-- The state variable's slot a read at bracket depth `depth` reads: at the call only for one
the function takes `inout` (Core's `old` is of an `inout` only). -/
def FnEnv.stateSlot (E : FnEnv env α) (v : Lower.StateVar env) (depth : Nat) : Slot :=
  { src := .state v.name (depth != 0 && E.inout.contains v.name), sort := E.sortOf v.type }

/-- The slot of the value `v`. -/
def FnEnv.slot (E : FnEnv env α) (v : ValId) : M Slot :=
  match E.sortV? v with
  | some sort => pure { src := .value v, sort }
  | none => fail (.internal s!"%{v.id} has no sort")

/-- **A scope as the elaboration reads it**: its slots by level, the latest binding last, which
mirror the scope (`ok`), and each slot's level; so a slot's position (the size less one less its
level) and the slot there are found in constant time, and a binding extends it in place. -/
structure Sc (Γ : Scope) where
  arr : Array Slot
  ok : arr.toList.reverse = Γ
  levels : Std.HashMap Src Nat

/-- The scope `Γ` as the elaboration reads it, its latest binding of each slot kept. -/
def Sc.ofScope (Γ : Scope) : Sc Γ :=
  let arr := Γ.reverse.toArray
  ⟨arr, by simp [arr], arr.zipIdx.foldl (fun m (sl, i) => m.insert sl.src i) {}⟩

/-- The scope with the slot `sl` bound. -/
def Sc.push {Γ : Scope} (S : Sc Γ) (sl : Slot) : Sc (sl :: Γ) :=
  ⟨S.arr.push sl, by simp [S.ok], S.levels.insert sl.src S.arr.size⟩

/-- The scope with the slots `fs` bound in order. -/
def Sc.pushAll {Γ : Scope} (S : Sc Γ) : (fs : Scope) → Sc (Γ.bindAll fs)
  | [] => cast (by simp [Scope.bindAll]) S
  | f :: fs => cast (by simp [Scope.bindAll]) ((S.push f).pushAll fs)

/-- The position of the slot `src`, if it is in scope. -/
def Sc.find? {Γ : Scope} (S : Sc Γ) (src : Src) : Option Nat :=
  (S.levels[src]?).map (S.arr.size - 1 - ·)

/-- The scope is as long as its slots, so a position below their size is in it (`mkFin`). -/
private theorem Sc.length {Γ : Scope} (S : Sc Γ) : Γ.length = S.arr.size := by
  simpa using (congrArg List.length S.ok).symm

/-- The scope's slot at a position is its slots' at that level (`mkVar`, `mkCaps`). -/
private theorem Sc.getElem? {Γ : Scope} (S : Sc Γ) {i : Nat} (h : i < S.arr.size) :
    Γ[i]? = S.arr[S.arr.size - 1 - i]? := by
  obtain ⟨arr, ok, _⟩ := S
  subst ok
  rw [List.getElem?_reverse (by simpa using h)]; simp

/-- **What the elaboration of an arm leaves of the scope `Γ` it extended**: the slots by level,
their first `n` mirroring `Γ`, and the levels; restored once the arm is built (`Left.restore`), so
a branch's other arm reads `Γ` again, nothing copied. -/
structure Left (Γ : Scope) where
  arr : Array Slot
  n : Nat
  le : n ≤ arr.size
  ok : (arr.toList.take n).reverse = Γ
  levels : Std.HashMap Src Nat

/-- The scope, left as it is. -/
def Sc.left {Γ : Scope} (S : Sc Γ) : Left Γ :=
  ⟨S.arr, S.arr.size, Nat.le_refl _, by rw [← Array.length_toList, List.take_length]; exact S.ok,
    S.levels⟩

/-- The scope `Γ` again: the slots bound past it dropped, with their levels. -/
def Left.restore {Γ : Scope} (L : Left Γ) : Sc Γ :=
  let levels := (L.arr.extract L.n L.arr.size).foldl (fun m sl => m.erase sl.src) L.levels
  ⟨L.arr.take L.n, by simpa using L.ok, levels⟩

/-- What a binding's elaboration leaves of the scope it extended, as left of the scope before it. -/
def Left.pop {sl : Slot} {Γ : Scope} (L : Left (sl :: Γ)) : Left Γ :=
  ⟨L.arr, L.n - 1, by have := L.le; omega, by
    simpa [List.dropLast_eq_take, List.take_take, Nat.min_eq_left L.le] using
      congrArg (·.reverse.dropLast.reverse) L.ok, L.levels⟩

/-- What the elaboration of a block bound to `fs` leaves, as left of the scope before them. -/
def Left.popAll {Γ : Scope} : (fs : Scope) → Left (Γ.bindAll fs) → Left Γ
  | [], L => cast (by simp [Scope.bindAll]) L
  | f :: fs, L =>
    (Left.popAll fs (cast (by simp [Scope.bindAll]) L : Left (Scope.bindAll (f :: Γ) fs))).pop

/-- A variable of the sort `s` at position `i` of `Γ`. -/
def mkVar {Γ : Scope} (S : Sc Γ) (s : Srt) (i : Nat) : M (Var Γ s) :=
  if h : i < S.arr.size then
    if hs : (S.arr[S.arr.size - 1 - i]?).map (·.sort) = some s then pure ⟨i, by rw [S.getElem? h]; exact hs⟩
    else fail (.internal s!"an operand at {i} is not of sort {Std.format s}")
  else fail (.internal "an operand is out of scope")

/-- Operands at the sorts `ss`, from their positions. -/
def mkArgs {Γ : Scope} (S : Sc Γ) : (ss : List Srt) → List Nat → M (Args Γ ss)
  | [], [] => pure .nil
  | s :: ss, i :: is => return .cons (← mkVar S s i) (← mkArgs S ss is)
  | _, _ => fail (.internal "an edge passes another number of operands")

/-- The captures of the slots `cs`, each the slot of `Γ` of the same value. -/
def mkCaps {Γ : Scope} (S : Sc Γ) : (cs : List Slot) → M (Caps Γ cs)
  | [] => pure .nil
  | sl :: cs => do
    let some i := S.find? sl.src | fail (.internal "a capture is not in scope")
    if h : i < S.arr.size then
      if hs : S.arr[S.arr.size - 1 - i]? = some sl then
        return .cons ⟨i, by rw [S.getElem? h]; exact hs⟩ (← mkCaps S cs)
    fail (.internal "a capture is in scope at another sort")

/-- A position of `Γ`. -/
def mkFin {Γ : Scope} (S : Sc Γ) (i : Nat) : M (Fin Γ.length) :=
  if h : i < S.arr.size then pure ⟨i, by rw [S.length]; exact h⟩
  else fail (.internal "an operand is out of scope")

/-- The position of the value `v`. -/
def posOf {Γ : Scope} (S : Sc Γ) (v : ValId) : M Nat :=
  match S.find? (Src.value v) with
  | some i => pure i
  | none => fail (.internal s!"%{v.id} is not in scope")

/-- The position of the value `v` in `Γ`, as an operand. -/
def operandAt {Γ : Scope} (S : Sc Γ) (v : ValId) : M (Fin Γ.length) := do
  mkFin S (← posOf S v)

/-- **What the site of the operation `o` gives it**, its value operands as `opnd` resolves them: a
function of the module and its tables, but for the operands. -/
def siteWith {β : Type} (E : FnEnv env α) (opnd : ValId → M β) (res : ValDecl env)
    {isig : InsnSig env} (typeArgs : TypeArgs env isig.scope) (args : Array ValId) :
    {sig : Sig} → Op env sig → M (sig.Args env β)
  | .values n, _ => vec n args.toList
  | .cell n, _ => match args.toList with
    | cell :: rest => return (E.local cell, ← vec n rest)
    | [] => fail (.internal "a cell operation takes a cell")
  | .callee n, _ => match args.toList with
    | f :: rest => do
      let some (.func target) := E.constV? f | fail (.internal "the callee is not a code constant")
      let xs ← vec n rest
      if let some d := E.defined[target]? then return (.defined target d, xs)
      return (.procedure target (E.vars.params target) (E.local res.id)
        (E.externs.contains target), xs)
    | [] => fail (.internal "base.callCode takes a callee")
  | .read, _ => pure false
  | .initial, _ => defaultOf E.policy E.init res.type
  | .made, _ => match typeArgs.args.toList, args.toList with
    | [⟨.type, τ⟩], [v] => return (E.local res.id, τ, ← opnd v)
    | _, _ => fail (.internal "base.refNew takes one type and one value")
where
  vec (n : Nat) (vs : List ValId) : M (Vector β n) := do
    let is ← vs.mapM opnd
    if h : is.length = n then return ⟨is.toArray, by simp [h]⟩
    else fail (.internal "an operation takes another number of operands")

/-- The operation of `r` applied to `n` operands, by the one table; or no Core form. -/
def classify [Core.Target env] (E : FnEnv env α) {isig : InsnSig env} (r : InsnRef env isig)
    (n : Nat) : M (Σ sig, Op env sig) :=
  match (E.info r n).op with
  | some o => pure o
  | none => fail (.noCoreForm r.name)

/-! ## Regions -/

/-- What an instruction of a region applying an operation is: a binder, an assertion, an assumption
as its reading takes it (a guard or not), a state variable's or a cell's read, or the table's. -/
inductive Shape (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] where
  | quant (free : Bool)
  | check (kind : Core.AssertKind)
  | assume (form : Assume) (guard : Bool)
  | read (v : Lower.StateVar env)
  | cell
  | op (o : Σ sig, Op env sig)

/-- **What the instruction at `k` of the region's block `b` is**, `r` applied to `n` operands, an
assumption a guard where `guards` (`RCtx.guards`): a function of the instruction and the module's
tables; read as an expression, it has no successors and no regions but a logical binder's. -/
def applyShape [Core.Target env] (E : FnEnv env α) (guards : Bool) (b : Block env α) (k : Nat)
    {isig : InsnSig env} (r : InsnRef env isig) (n : Nat) (branches ownsRegions : Bool) :
    M (Shape env) := do
  if branches then fail .regionShape
  if ownsRegions then
    unless Core.logicalOwner r.name do fail .regionShape
    return .quant (Core.freeBinder r.name)
  let i := E.info r n
  if let some kind := i.kind then return .check kind
  if let some why := i.why then
    if Lower.restates b k then return .assume (.restated why) guards
    if why == .downcast then return .assume .downcast guards
    if Lower.bareFact b k then return .assume .fact guards
    fail (.notExpression r.name)
  if let some sv := i.getter then return .read sv
  if r.name == (Base.refGet.ref (e := env)).name then return .cell
  match i.op with
  | some o => return .op o
  | none => fail (.noCoreForm r.name)

/-- The sort of a logical binder's index, by the binder: an integer's or a string's. -/
def indexSort (name : Name) : Option Srt :=
  if name == Core.Vocab.forallStrTrigger.name || name == Core.Vocab.forallStrFree.name then some .string
  else if Core.logicalOwner name then some .int else none

/-- Whether a literal is a float, which has no Core value: unread, the pivot holds its tombstone. -/
def isFloat : Const → Bool
  | .float _ => true
  | _ => false

/-- Whether the pivot holds the literal `c` of `v` as a tombstone: an unread float, or a code
constant, which a call takes from the constant (`FnEnv.constV?`), never by position. -/
def tombstone (E : FnEnv env α) (v : ValId) (c : Const) : Bool :=
  (isFloat c && !E.isUsed v) || c matches .func _

/-- What a region's elaboration knows of where it is: inside an `ensures` clause, inside a binder
(whose exit leaves the bracket depth it entered at), whether it guards and is a specification. -/
structure RCtx where
  inEnsures : Bool
  nested : Bool
  /-- Whether each assumption is a guard: not in a definition's body or a trigger, nor below one. -/
  guards : Bool := true
  /-- Whether the region is a specification (a clause, a loop invariant, a binder's body, not a
  definition's body or a trigger), reading only expressions: no call, choice or effect. -/
  spec : Bool := true

/-- The successors' labels of a block. -/
def succLabels (b : Block env α) : List Label := b.term.succs.toList.map (·.label)

/-- **A depth-first search** from the blocks on `stack`, each with the successors it has still to
take, marking each block reached (`1` on the stack, `2` finished) and finishing it into `post`,
in at most `fuel` steps.  Refuses a jump to no block of the region and a cycle. -/
def search (index : Std.HashMap Label Nat) (succs : Nat → List Label) (labelAt : Nat → Label)
    (termAt : Nat → Nat) :
    Nat → Array (Nat × List Label) → Array UInt8 → Array Nat → M (Array UInt8 × Array Nat)
  | 0, _, _, _ => fail (.internal "a region's search takes more steps than it has edges")
  | fuel + 1, stack, mark, post =>
    match stack.back? with
    | none => pure (mark, post)
    | some (i, []) => search index succs labelAt termAt fuel stack.pop (mark.set! i 2) (post.push i)
    | some (i, k :: rest) =>
      let stack := stack.set! (stack.size - 1) (i, rest)
      if k == Label.exit then search index succs labelAt termAt fuel stack mark post
      else match index[k]? with
        | none => located (labelAt i) (termAt i) (fail .regionShape)
        | some j => match mark[j]! with
          | 0 => search index succs labelAt termAt fuel (stack.push (j, succs j)) (mark.set! j 1) post
          | 1 => located (labelAt i) (termAt i) (fail .regionShape)
          | _ => search index succs labelAt termAt fuel stack mark post

/-- **A region's plan**, of its blocks `bs`: each label's position; the positions in dependency
order (after the blocks it jumps to, the entry last; a depth-first search from the entry, then
from each block it misses); and the bracket depth each block is entered at, from `depth0` at the
entry (`0` where it does not reach).  Refuses a jump to no block, a cycle, a reading of the state
at the call outside an `ensures` clause or below depth `0`, a block entered at two depths, and a
binder's region exited at another depth than entered. -/
def regionPlan (rc : RCtx) (bs : Array (Block env α)) (depth0 : Nat) :
    M (Std.HashMap Label Nat × Array Nat × Array Nat × Array Bool) := do
  let some entry := bs[0]? | fail (.internal "a region has no entry")
  let index : Std.HashMap Label Nat := bs.zipIdx.foldl (fun m (b, i) => m.insert b.label i) {}
  let succs (i : Nat) : List Label := ((bs[i]?).map succLabels).getD []
  let labelAt (i : Nat) : Label := ((bs[i]?).map (·.label)).getD entry.label
  let termAt (i : Nat) : Nat := ((bs[i]?).map (·.instrs.size)).getD 0
  -- Each step of the search either takes an edge or finishes a block.
  let steps := bs.foldl (fun n b => n + b.term.succs.size + 2) 1
  let mut mark : Array UInt8 := Array.replicate bs.size 0
  let mut post : Array Nat := #[]
  let mut reach : Array Bool := #[]
  for root in (#[0] ++ (List.range' 1 (bs.size - 1)).toArray) do
    if mark[root]! != 0 then continue
    (mark, post) ← search index succs labelAt termAt steps #[(root, succs root)] (mark.set! root 1) post
    if root == 0 then reach := mark.map (· != 0)
  -- The entry last: it is the root of the first search, and a later root never reaches it.
  let order := post.filter (· != 0) |>.push 0
  let mut depthIn : Array (Option Nat) := Array.replicate bs.size none
  depthIn := depthIn.set! 0 (some depth0)
  for i in order.reverse do
    let some b := bs[i]? | continue
    let some d0 := depthIn[i]! | continue
    let mut d := d0
    for (ins, k) in b.instrs.zipIdx do
      if let .apply _ _ r .. := ins then
        let δ := bracketOf r.name
        if δ > 0 then
          unless rc.inEnsures do located b.label k (fail (.atCallOutsideEnsures r.name))
          d := d + 1
        else if δ < 0 then
          if d == 0 then located b.label k (fail (.atCallUneven b.label))
          d := d - 1
    for k in b.term.succs do
      if k.label == Label.exit then
        if rc.nested && d != depth0 then located b.label b.instrs.size (fail (.atCallUneven b.label))
      else match index[k.label]? with
        | some j => match depthIn[j]! with
          | some d' => if d' != d then located k.label 0 (fail (.atCallUneven k.label))
          | none => depthIn := depthIn.set! j (some d)
        | none => pure ()
  return (index, order, depthIn.map (·.getD 0), reach)

/-- How many edges of the region's blocks `bs` enter each, by position (`index` their labels'
positions): a block one edge enters is written in its arm (`Arm.nest`), any other in the graph. -/
def incoming (bs : Array (Block env α)) (index : Std.HashMap Label Nat) : Array Nat :=
  bs.foldl (init := Array.replicate bs.size 0) fun acc b =>
    b.term.succs.foldl (init := acc) fun acc t => match index[t.label]? with
      | some j => acc.modify j (· + 1)
      | none => acc

/-- A logical binder, elaborated: its index, the index's sort, its captures, body and triggers. -/
structure Binder (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] where
  index : ValId
  sort : Srt
  caps : Scope
  body : Region env .bool ⟨[⟨.value index, sort⟩], caps⟩
  triggers : Array (Σ t : Srt, Σ index : ValId, Σ caps : Scope,
    Region env t ⟨[⟨.value index, sort⟩], caps⟩)

/-- What the binder captures, its triggers' captures included. -/
def Binder.allCaps (bd : Binder env) : List Slot :=
  bd.triggers.foldl (fun acc ⟨_, _, cs, _⟩ => acc ++ cs) bd.caps

/-- The binder's triggers over the scope `Γ`, each passed its captures. -/
def Binder.triggersIn {Γ : Scope} (bd : Binder env) (S : Sc Γ) : M (Triggers env bd.sort Γ) :=
  bd.triggers.foldrM (init := .nil) fun ⟨t, index, caps, r⟩ rest => do
    return .cons t index caps r (← mkCaps S caps) rest

/-- What the elaboration of a region's blocks reads, computed once for the region. -/
structure RPlan (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] (α : Type) where
  guards : Bool
  bs : Array (Block env α)
  index : Std.HashMap Label Nat
  incoming : Array Nat
  depthIn : Array Nat
  at_ : Array Nat
  binders : Array (Std.HashMap Nat (Binder env))

/-- Whether the block at `j` is written in the arm of the one edge that enters it. -/
@[inline] def RPlan.nested (P : RPlan env α) (j : Nat) : Bool := j != 0 && P.incoming.getD j 0 == 1

/-- A block's parameters as slots. -/
def paramSlots (E : FnEnv env α) (b : Block env α) : Scope :=
  (b.params.map fun p => ({ src := .value p.id, sort := E.sortOf p.type } : Slot)).toList

/-- **The body of the region's block `b`, at `bi`, from its `k`th instruction on**, over `Γ`, at
bracket depth `depth`, the graph's interfaces in `G`: its bindings, then its exit, each block one
edge enters written in that edge's arm, its parameters bound; with what it leaves (`Left`). -/
def buildBody [Core.Target env] (fuel : Nat) (E : FnEnv env α) (P : RPlan env α) (G : Array Iface)
    (s : Srt) (b : Block env α) (bi k depth : Nat) {Γ : Scope} (S : Sc Γ) :
    M (Body env G s Γ × Left Γ) := do
  if h : k < b.instrs.size then
    let ins := b.instrs[k]
    let res := ins.result
    if let .const _ _ c := ins then
      if tombstone E res.id c then
        let (rest, L) ← buildBody fuel E P G s b bi (k + 1) depth S
        return (.skip rest, L)
    let t := match E.sortV? res.id with
      | some t => t
      | none => E.sortOf res.type
    let cond (args : Array ValId) : M (Var Γ .bool) := match args.toList with
      | [c] => do mkVar S .bool (← posOf S c)
      | _ => fail (.internal "an assertion or an assumption takes a condition")
    let (rhs, depth') ← located b.label k (match ins with
      | .const _ _ c => pure (Rhs.lit c, depth)
      | .apply _ _ r ta args succs regions => do
        let depth' := (depth + bracketOf r.name).toNat
        let shape ← applyShape E P.guards b k r args.size (!succs.isEmpty) (!regions.isEmpty)
        let rhs ← match shape with
          | .quant free => do
            let some bd := (P.binders.getD bi {})[k]? | fail (.internal "a binder was not elaborated")
            pure (Rhs.quant r.name free bd.index bd.sort bd.caps bd.body
              (← mkCaps S bd.caps) (← bd.triggersIn S))
          | .check kind => pure (Rhs.check r.name kind (← cond args))
          | .assume form g =>
            pure ((if g then Rhs.guard else Rhs.assume) r.name form (← cond args))
          | .read sv =>
            let some i := S.find? (E.stateSlot sv depth).src | fail (.internal "a state read is not in scope")
            pure (Rhs.read r.name (← mkFin S i))
          | .cell => match args.toList with
            | [c] => pure (Rhs.read r.name (← operandAt S c))
            | _ => fail (.internal "base.refGet takes one cell")
          | .op ⟨_, o⟩ => pure (Rhs.op r.name o (← siteWith E (operandAt S) res ta args o))
        pure (rhs, depth'))
    let (rest, L) ← buildBody fuel E P G s b bi (k + 1) depth' (S.push { src := .value res.id, sort := t })
    return (.bind res.id t rhs rest, L.pop)
  else
    located b.label b.instrs.size do
    let arm (k : Target.Raw) (S : Sc Γ) : M (Arm env G s Γ × Left Γ) := do
      if k.label == Label.exit then
        match k.args.toList with
        | [v] => return (.ret (← mkVar S s (← posOf S v)), S.left)
        | _ => fail (.internal "a return passes another number of values")
      let some j := P.index[k.label]? | fail (.internal "an edge to no block of the region")
      if P.nested j then
        let some bt := P.bs[j]? | fail (.internal "an edge to no block of the region")
        let formals := paramSlots E bt
        let args ← mkArgs S formals.sorts (← k.args.toList.mapM (posOf S))
        match fuel with
        | 0 => fail (.internal "blocks nest deeper than the region has blocks")
        | fuel + 1 =>
          let (body, L) ← located bt.label 0
            (buildBody fuel E P G s bt j 0 (P.depthIn.getD j 0) (S.pushAll formals))
          return (.nest bt.label formals args body, L.popAll formals)
      let t := P.at_.getD j 0
      if ht : t < G.size then
        let args ← mkArgs S G[t].formals.sorts (← k.args.toList.mapM (posOf S))
        let caps ← mkCaps S G[t].caps
        return (.go ⟨⟨t, ht⟩, args, caps⟩, S.left)
      else fail (.internal "an edge to a block not built")
    match b.term.plain? with
    | some (.jump k) =>
      let (a, L) ← arm k S
      return (.exit (.jump a), L)
    | some (.branch c t f) =>
      let c ← mkVar S .bool (← posOf S c)
      let (a, L) ← arm t S
      let (a', L') ← arm f L.restore
      return (.exit (.branch c a a'), L')
    | some .unreachable => return (.exit .unreachable, S.left)
    | none => fail .regionShape
termination_by (fuel, b.instrs.size - k)

/-- The tree rooted at the block at `root`: it and, from each, every block one edge enters, once. -/
def treeOf (P : RPlan env α) (root : Nat) : Nat → List Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | _, [], acc => acc
  | fuel + 1, j :: rest, acc =>
    let kids := ((P.bs[j]?).map fun b => b.term.succs.toList.filterMap fun t =>
      (P.index[t.label]?).filter P.nested).getD []
    treeOf P root fuel (kids ++ rest) (acc.push j)

/-- **A tree of the region's blocks, elaborated**: the block `b` at `i`, one the graph holds or
the entry, with every block one edge enters below it written in that edge's arm; its interface
(its parameters, then what the tree reads and does not define, the graph's captures of the edges
it leaves by included, in the order it first reads them) and its body over them. -/
def elabTree [Core.Target env] (E : FnEnv env α) (P : RPlan env α) (G : Array Iface) (s : Srt)
    (i : Nat) (b : Block env α) : M (Σ I : Iface, Body env G s I.scope) := do
  let tree := treeOf P i (P.bs.size + 1) [i] #[]
  let blocks := tree.filterMap fun j => (P.bs[j]?).map (j, ·)
  let local_ : Std.HashSet Src := blocks.foldl (init := {}) fun acc (_, bj) =>
    let acc := bj.params.foldl (fun acc p => acc.insert (.value p.id)) acc
    bj.instrs.foldl (fun acc ins => acc.insert (.value ins.result.id)) acc
  let mut seen : Std.HashSet Src := {}
  let mut caps : Array Slot := #[]
  let capture (seen : Std.HashSet Src) (caps : Array Slot) (sl : Slot) :
      Std.HashSet Src × Array Slot :=
    if local_.contains sl.src || seen.contains sl.src then (seen, caps)
    else (seen.insert sl.src, caps.push sl)
  for (j, bj) in blocks do
    let nested := P.binders.getD j {}
    let mut d := P.depthIn.getD j 0
    for (ins, k) in bj.instrs.zipIdx do
      if let .apply _ _ r _ args _ _ := ins then
        d := (d + bracketOf r.name).toNat
        -- A callee is read off the module, never from a slot.
        let callee := r.name == (Base.callCode.ref (e := env)).name
        for (v, n) in args.zipIdx do
          if callee && n == 0 && (E.constV? v).any (· matches .func _) then continue
          (seen, caps) := capture seen caps (← E.slot v)
        if let some sv := E.getters[r.name]? then
          (seen, caps) := capture seen caps (E.stateSlot sv d)
        if let some bd := nested[k]? then
          for sl in bd.allCaps do (seen, caps) := capture seen caps sl
    for v in bj.term.args do (seen, caps) := capture seen caps (← E.slot v)
    for t in bj.term.succs do
      for v in t.args do (seen, caps) := capture seen caps (← E.slot v)
      if let some jt := P.index[t.label]? then
        unless P.nested jt do
          if let some I := G[P.at_.getD jt 0]? then
            for sl in I.caps do (seen, caps) := capture seen caps sl
  let I : Iface := { formals := paramSlots E b, caps := caps.toList }
  let (body, _) ← buildBody (P.bs.size + 1) E P G s b i 0 (P.depthIn.getD i 0) (Sc.ofScope I.scope)
  return ⟨I, body⟩

mutual

/-- **A region's blocks `bs`, elaborated** at the bracket depth `depth0`, returning `s`: its
entry's interface (its parameters, then what it captures) and the graph of the blocks several
edges enter, each with the blocks below it one edge enters. -/
def elabRegion [Core.Target env] (fuel : Nat) (E : FnEnv env α) (rc : RCtx)
    (bs : Array (Block env α)) (s : Srt) (depth0 : Nat) : M (Σ I : Iface, Region env s I) :=
  match fuel with
  | 0 => fail (.internal "regions nest deeper than the function has blocks")
  | fuel + 1 => do
  let (index, order, depthIn, _) ← regionPlan rc bs depth0
  -- Each block's binders, elaborated first: their captures are its uses.
  let mut binders : Array (Std.HashMap Nat (Binder env)) := #[]
  for (b, j) in bs.zipIdx do
    binders := binders.push (← blockBinders fuel E rc b (depthIn.getD j 0))
  let P : RPlan env α := { guards := rc.guards, bs, index, incoming := incoming bs index, depthIn
                           at_ := Array.replicate bs.size 0, binders }
  -- Each tree, its successors' first.
  let mut acc : Σ G : Array Iface, Graph env s G := ⟨#[], .nil⟩
  let mut at_ : Array Nat := P.at_
  for j in order do
    if P.nested j then continue
    let some b := bs[j]? | continue
    let ⟨G, graph⟩ := acc
    let ⟨I, body⟩ ← located b.label 0 (elabTree E { P with at_ } G s j b)
    if j == 0 then return ⟨I, .mk graph b.label body⟩
    at_ := at_.set! j G.size
    acc := ⟨G.push I, .snoc graph b.label I body⟩
  fail (.internal "a region has no entry")

/-- **The binders of the block `b`** by position, entered at depth `depth`: each at its depth. -/
def blockBinders [Core.Target env] (fuel : Nat) (E : FnEnv env α) (rc : RCtx) (b : Block env α)
    (depth : Nat) : M (Std.HashMap Nat (Binder env)) :=
  match fuel with
  | 0 => fail (.internal "regions nest deeper than the function has blocks")
  | fuel + 1 => do
  let mut nested : Std.HashMap Nat (Binder env) := {}
  let mut d := depth
  for (ins, k) in b.instrs.zipIdx do
    if let .apply _ _ r _ args succs regions := ins then
      d := (d + bracketOf r.name).toNat
      unless regions.isEmpty && succs.isEmpty do
        discard <| located b.label k
          (applyShape E rc.guards b k r args.size (!succs.isEmpty) (!regions.isEmpty))
        nested := nested.insert k (← located b.label k (elabBinder fuel E rc regions d))
  return nested

/-- **A logical binder's regions**, at bracket depth `depth`: its body, whose entry takes the index,
an integer or a string, and its triggers, each entered at an index of its own of the same sort. -/
def elabBinder [Core.Target env] (fuel : Nat) (E : FnEnv env α) (rc : RCtx)
    (regions : Array (Strata.Dyn.Region env α)) (depth : Nat) : M (Binder env) :=
  match fuel with
  | 0 => fail (.internal "regions nest deeper than the function has blocks")
  | fuel + 1 => do
  let some body := regions[0]? | fail (.internal "a universal binder has no body")
  let ⟨index, sort, caps, region⟩ ← elabIndexed fuel E rc depth .bool body
  unless sort == .int || sort == .string do
    fail (.internal "a universal binder's variable is neither an integer nor a string")
  let mut triggers := #[]
  for r in regions.extract 1 do
    let some ret := (r.blocks.findSome? fun b => match b.term.plain? with
      | some (.jump k) => if k.label == Label.exit then k.args[0]? else none
      | _ => none) | fail .regionShape
    let ⟨ti, ts, tc, tr⟩ ← elabIndexed fuel E { rc with guards := false } depth
      ((E.sortV? ret).getD .bool) r
    if h : ts = sort then triggers := triggers.push ⟨_, ti, tc, h ▸ tr⟩
    else fail .regionShape
  return { index, sort, caps, body := region, triggers }

/-- **A region of a binder**, returning `t`, at bracket depth `depth`: entered at the binder's
index, its one parameter, and capturing what it reads. -/
def elabIndexed [Core.Target env] (fuel : Nat) (E : FnEnv env α) (rc : RCtx) (depth : Nat)
    (t : Srt) (r : Strata.Dyn.Region env α) :
    M (Σ index : ValId, Σ sort : Srt, Σ caps : Scope, Region env t ⟨[⟨.value index, sort⟩], caps⟩) :=
  match fuel with
  | 0 => fail (.internal "regions nest deeper than the function has blocks")
  | fuel + 1 => do
  let ⟨I, region⟩ ← elabRegion fuel E { rc with nested := true } r.blocks t depth
  let some ({ src := .value index, sort } : Slot) := I.formals[0]? | fail .regionShape
  if h : I = ⟨[⟨.value index, sort⟩], I.caps⟩ then return ⟨index, sort, I.caps, h ▸ region⟩
  else fail .regionShape

end

/-! ## Bodies, clauses and definitions -/

/-- **The locals of a procedure**: its parameters, the state variables it takes, then every
value its body's blocks define, each once (a cell's slot at its contents' sort). -/
def procLocals (E : FnEnv env α) : M Scope := do
  let mut Λ : Array Slot := E.fn.params.map fun p => { src := .value p.id, sort := E.sortOf p.type }
  for (v, _) in E.taken do Λ := Λ.push { src := .state v.name false, sort := E.sortOf v.type }
  for b in E.fn.blocks do
    for ins in b.instrs do Λ := Λ.push (← E.slot ins.result.id)
  return Λ.toList

/-- **The clause scope of a procedure**: its parameters, the state variables it takes now, those
it takes `inout` at the call, then its result. -/
def clauseScope (E : FnEnv env α) : Scope :=
  (E.fn.params.map (fun (p : ValDecl env) => ({ src := .value p.id, sort := E.sortOf p.type } : Slot)) ++
    E.taken.map (fun ((v, _) : Lower.StateVar env × Bool) =>
      ({ src := .state v.name false, sort := E.sortOf v.type } : Slot)) ++
    (E.taken.filter (fun (p : Lower.StateVar env × Bool) => p.2)).map (fun ((v, _) : Lower.StateVar env × Bool) =>
      ({ src := .state v.name true, sort := E.sortOf v.type } : Slot)) ++
    #[({ src := .result, sort := E.sortOf E.fn.retType } : Slot)]).toList

/-- What an instruction of a body is: a loop invariant, a table's operation or a logical binder. -/
inductive ItemShape (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] where
  | head
  | op (o : Σ sig, Op env sig)
  | quant (free : Bool)

/-- **What the instruction `ins` of a body is**: a function of it and the module's tables. -/
def itemShape [Core.Target env] (E : FnEnv env α) : Instruction env α → M (ItemShape env)
  | .const .. => fail (.internal "a literal is no item of a body")
  | ins@(.apply _ _ r _ args succs regions) => do
    unless succs.isEmpty do fail (.internal s!"{r.name.escaped} has successors")
    if ins.isLoopInvariant then return .head
    if regions.isEmpty then
      if bracketOf r.name != 0 then fail (.atCallOutsideEnsures r.name)
      return .op (← classify E r args.size)
    unless Core.logicalOwner r.name do fail (.internal s!"{r.name.escaped} owns a non-logical region")
    return .quant (Core.freeBinder r.name)

/-- **An instruction of a body**, at `k` of `b`, over the locals `Λ`: a loop head or its command. -/
def elabItem [Core.Target env] (E : FnEnv env α) {Λ : Scope} (S : Sc Λ)
    (b : Block env α) (k : Nat) (ins : Instruction env α) : M (Head env Λ ⊕ Cmd env Λ) :=
  located b.label k do
  let res := ins.result
  match ins with
  | .const _ _ c => return .inr (if tombstone E res.id c then .skip k else .lit k res.id c)
  | .apply _ _ r ta args _ regions =>
    match ← itemShape E ins with
    | .head =>
      let some region := regions[0]? | fail (.internal "base.loopInvariant takes one region")
      let ⟨I, reg⟩ ← elabRegion E.fuel E { inEnsures := false, nested := false } region.blocks .bool 0
      if h : I = ⟨[], I.caps⟩ then
        return .inl { pos := k, name := r.name, result := res.id, caps := I.caps, region := h ▸ reg
                      actuals := ← mkCaps S I.caps }
      else fail .regionShape
    | .op ⟨_, o⟩ =>
      let dst ← mkFin S (← posOf S res.id)
      return .inr (.op k dst r.name o (← siteWith E (operandAt S) res ta args o))
    | .quant free =>
      let dst ← mkFin S (← posOf S res.id)
      let bd ← elabBinder E.fuel E { inEnsures := false, nested := false } regions 0
      return .inr (.quant k dst r.name free bd.index bd.sort bd.caps bd.body
        (← mkCaps S bd.caps) (← bd.triggersIn S))

/-- **A block of a body of `n` blocks**, over the locals `Λ`, its labels' positions `labels`. -/
def elabPBlock [Core.Target env] (E : FnEnv env α) {Λ : Scope} (S : Sc Λ)
    (labels : Std.HashMap Label Nat) (n : Nat) (bi : Nat) (b : Block env α) :
    M (PBlock env Λ n) := do
  if bi != 0 && !b.params.isEmpty then
    located b.label 0 (fail (.internal "a block other than the entry has parameters"))
  let mut heads := #[]
  let mut cmds := #[]
  for (ins, k) in b.instrs.zipIdx do
    match ← elabItem E S b k ins with
    | .inl h => heads := heads.push h
    | .inr c => cmds := cmds.push c
  let target (k : Target.Raw) : M (Fin n) := do
    if k.label == Label.exit then fail .armLeaves
    if labels[k.label]? == some 0 then fail (.internal "an edge targets the entry block")
    unless k.args.isEmpty do fail (.internal s!"the edge to ^{k.label.name.escaped} passes arguments")
    let some j := labels[k.label]? | fail (.internal "an edge to no block")
    if h : j < n then pure ⟨j, h⟩ else fail (.internal "an edge to no block")
  let term ← located b.label b.instrs.size do
    match b.term.plain? with
    | some (.jump k) =>
      if k.label == Label.exit then
        match k.args.toList with
        | [v] => pure (Term.ret (← mkFin S (← posOf S v)))
        | _ => fail (.internal s!"a return passes {k.args.size} values")
      else pure (.goto (← target k))
    | some (.branch c t f) => pure (.branch (← mkFin S (← posOf S c)) (← target t) (← target f))
    | some .unreachable => pure .unreachable
    | none => fail (.internal "the terminator is not a jump, a branch or unreachable")
  return { label := b.label, heads, cmds, term }

/-- **A clause** over the clause scope `Ω`: its region, entered with the result if it is an
`ensures` clause, and its captures. -/
def elabClause [Core.Target env] (E : FnEnv env α) {Ω : Scope} (S : Sc Ω)
    (isEnsures : Bool) (c : Clause env α) : M (PClause env Ω) := do
  let ⟨I, reg⟩ ← elabRegion E.fuel E { inEnsures := isEnsures, nested := false } c.region.blocks .bool 0
  let actual := if isEnsures then (S.find? Src.result).toList else []
  return { free := c.free, message := c.message, I := I, region := reg
           args := ← mkArgs S I.formals.sorts actual, caps := ← mkCaps S I.caps }

/-- **A procedure**: its locals, its clauses over its clause scope (`clauseScope`), its blocks. -/
def elabProc [Core.Target env] (E : FnEnv env α) : M (Proc env) := do
  let fn := E.fn
  let Λ ← procLocals E
  let pos := Sc.ofScope Λ
  let labels : Std.HashMap Label Nat := fn.blocks.zipIdx.foldl (fun m (b, i) => m.insert b.label i) {}
  let n := fn.blocks.size
  let blocks ← fn.blocks.zipIdx.mapM fun (b, bi) => elabPBlock E pos labels n bi b
  let some blocks := if h : blocks.size = n then some (⟨blocks, h⟩ : Vector _ n) else none
    | fail (.internal "a block was lost")
  let Ω := clauseScope E
  let posΩ := Sc.ofScope Ω
  let requires ← fn.contract.requires.mapM (elabClause E posΩ false)
  let ens ← fn.contract.ensures.mapM (elabClause E posΩ true)
  return { name := fn.name, Λ, Ω, requires, ensures := ens, n, blocks }

/-- **A function with a definition**: its body as a region of its formals, which captures nothing. -/
def elabDef [Core.Target env] (E : FnEnv env α) : M (Def env) := do
  let ret := E.sortOf E.fn.retType
  let ⟨I, body⟩ ← elabRegion E.fuel E { inEnsures := false, nested := false, guards := false }
    E.fn.blocks ret 0
  if h : I = ⟨I.formals, []⟩ then return { name := E.fn.name, formals := I.formals, ret, body := h ▸ body }
  else fail (.internal "a definition's body captures a value")

/-- An operation's operands as variables of a name of their own, distinct by position, each at
the sort `sortAt` gives its position. -/
def operandVars {sig : Sig} {n : Nat} (sortAt : Nat → Srt) (site : sig.Args env (Fin n)) :
    sig.Args env Expr :=
  Sig.Args.map (fun i => var { name := s!"$operand{i.val}", ty := sortAt i.val }) site

/-- The sort of the position `i` of `Γ`. -/
def Scope.sortAt (Γ : Scope) (i : Nat) : Srt := ((Γ[i]?).map (·.sort)).getD .bool

end

end Strata.Dyn.Pivot
