/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.ContractSem.Interp
public import StrataDyn.ContractSem.Outcome
public import StrataDyn.Util.Trace

set_option autoImplicit false

/-!
# The step relation

One step relation over one activation of one function, parametric in what a call does.

**Configurations.**  A configuration (`Conf`) is a stack of frames, the top one first: the body
the activation runs (a function's, or a contract region's), and one frame per region a rule is
running, each with its body, the point of its owner, its control point, its values, and the
paused rule of its current instruction.  Beside the stack: the state at the call, which a bracket
reads (`atEntry`), the current state, and the bracket's depth.  Values are the engine's tagged
values; an operand of the wrong tag, a missing value, an operation the interpretation has no rule
for and a malformed transfer end the run unsupported as ill-typed, which no step of a well-typed
configuration does.

**The reading of a rule's tree**, a tree over the relation's requests (`ContractSem/Req.lean`), a
machine rule's lifted, one constructor of the tree per step: an instruction starts what its
operation's name links to (`Interp.index`), its rule on its operands or one of the machine's
instructions (`refNew`, `refGet`, `refSet`, `callCode`) as a tree of one request (a literal binds
its value at once, a loop invariant binds `()` without running its region); a result is bound and
control moves on; a stop exits along a successor, runs the rule again, or ends the run by the
fault's polarity; a choice is any number; an update of the world, a cell request and most logical
requests are answered in place; a region request pushes the region's body, whose exit pops it and
resumes the rule; a call is the call reading's.  Inside the entry-state bracket, cells and the
world are read in the state at the call.  **A contract region and the bracket write nothing**: a
write of a cell is declined there, and so is a world update that would change the world.  A new
cell and a new captures cell go where the interpretation's allocator allows.  `any` answers only a
value that holds no ref and no closure, so a choice grants access to no cell.  A request with a
choice that has no answer (no place the allocator allows, no value holding no handle, no world the
havoc allows) is declined, so a run stops without an end only at a call the reading gives no reply,
such as one whose contract allows none.

**Calls.**  A call resolves its closure to a function of the module, with what the closure
captured and the call's arguments of its parameters' tags (an `Invocation`); the `requires`
clauses are evaluated in order in the current state; a false or undefined one fails the caller at
the call, an unsupported one ends it unsupported; otherwise the reading
`C` gives the call's replies (`Reply`): a completion resumes the caller in its state, a failure or
an unsupported end of the callee ends the caller with this call site added to the chain, a block
blocks it, and a contract the reading cannot read (`unread`) ends the caller unsupported at the
call, as its own end.  A function the interpretation gives no signature is ill-typed to call.  The
check of a closure is the machine's (`fitsCaps`).  A contract region makes no call and allocates
nothing: either ends its run unsupported.

**The exit** of a function's body evaluates the checked `ensures` clauses in order, then a defined
function's `writes` frame, and ends completed or failed at the first that fails.  The exit of a
contract region's body is the region's value.

**Clauses** are read by a region denotation `D`, a parameter (`Den`): `StrataDyn/ContractSem/Clause.lean`
defines it from this relation, by recursion on the nesting of regions.  The universal binders
read their body through it at every index of the binder's sort, an integer or a string
(`IndexSort`).

The deterministic steps are one function, `Conf.det`; the relation adds the steps with a choice:
a number, a place for a new cell or captures cell, any value, any world the havoc allows, and the
call reading's end.
-/

namespace Strata.Dyn.ContractSem

open Exec

@[expose] public section

variable {env : Env Unit} [base ≼ env] {α : Type}

/-! ## Calls and contracts' contexts -/

section
variable (Γ : Interp) (M : Module.Raw env α)

/-- **A typed call**: function `idx` of the module, whose parameters have the tags `params` and
whose result has the tag `ret`, with arguments of those tags. -/
structure Invocation where
  idx : Nat
  lt : idx < M.funcs.size
  params : List Ty
  ret : Ty
  sig : Γ.sig (M.funcs[idx]'lt) = some (params, ret)
  args : Args Γ.I params

/-- **What a call of `c` may give its caller**: an end of the callee's activation, with a value of
its result's tag (`ends`); or, where the callee's contract is unsupported at some reply, the
caller's own unsupported end at the call (`unread`). -/
inductive Reply (c : Invocation Γ M) where
  | ends (o : End (Γ.I c.ret) Γ.S)
  | unread (why : Why)

/-- **A call reading**: what each call may give, from the state at the call. -/
abbrev Calls : Type := (c : Invocation Γ M) → Γ.S → Reply Γ M c → Prop

/-- What no call changes or grants: a relation between the state at a call and the result and
the state at its return. -/
abbrev Law : Type := (c : Invocation Γ M) → Γ.S → Γ.I c.ret → Γ.S → Prop

/-- An activation's entry: a call, and the state at the call. -/
structure Entry where
  call : Invocation Γ M
  state : Γ.S

end

/-- The value of a contract region: what every run returns; undefined when some run fails, blocks
at a false assumption, does not end or disagrees; unsupported when some run reaches a gap or an
ill-typed step. -/
inductive SpecVal (V : Type) where
  | value (v : V)
  | undefined
  | unsupported (why : Why)

/-- What a contract region sees: values, the state at the call, the current state, and the depth
of the entry-state bracket it starts in: `0` for a clause, the binder's for a binder's body. -/
structure Ctx (V S : Type) where
  vals : ValId → Option V
  entry : S
  now : S
  depth : Nat := 0

/-- The values `vals` with the parameters `ds` bound to `vs`, one each. -/
def bindParams {V : Type} (vals : ValId → Option V) (ds : Array (ValDecl env)) (vs : List V) :
    Option (ValId → Option V) :=
  if ds.size = vs.length then
    some ((ds.toList.zip vs).foldl (fun f (d, v) x => if x = d.id then some v else f x) vals)
  else none

section
variable {Γ : Interp} {M : Module.Raw env α}

/-- The function a call runs. -/
abbrev Invocation.fn (c : Invocation Γ M) : Func env α := M.funcs[c.idx]'c.lt

/-- What a call's contract sees: its parameters bound to its arguments. -/
def Invocation.vals (c : Invocation Γ M) : ValId → Option (Dyn Γ.I) :=
  (bindParams (fun _ => none) c.fn.params c.args.toList).getD fun _ => none

/-- Whether the function a call runs is defined. -/
abbrev Invocation.defined (c : Invocation Γ M) : Bool := !c.fn.extern

end

/-- **A region denotation**: the value of a region, run on arguments in a context. -/
abbrev Den (Γ : Interp) (env : Env Unit) (α : Type) : Type :=
  Region env α → Ctx (Dyn Γ.I) Γ.S → List (Dyn Γ.I) → SpecVal (Dyn Γ.I)

/-! ## Verdicts on clauses and frames -/

/-- The verdict on clauses read in order, as checked ones. -/
inductive Verdict where
  | ok
  | fails (k : Nat)
  | unsupported (why : Why)

section
variable (Γ : Interp)

/-- **A region's value as a truth value**: a Boolean's truth; another value is ill-typed; an
undefined or unsupported region stays so.  Every reading of a clause's or a binder's body's
value goes through it, so a value of the wrong tag is unsupported wherever it is read. -/
def SpecVal.bool : SpecVal (Dyn Γ.I) → SpecVal Bool
  | .value x =>
    match Γ.truth x with
    | some b => .value b
    | none => .unsupported .illTyped
  | .undefined => .undefined
  | .unsupported w => .unsupported w

/-- A Boolean value's truth is itself. -/
@[simp] theorem SpecVal.bool_ofBool (b : Bool) :
    SpecVal.bool Γ (.value ⟨Γ.bool, Γ.ofBool b⟩) = .value b := by
  simp [SpecVal.bool, Interp.truth_ofBool]

/-- **Checked clauses in order**, each with its index: the first that is undefined or false
fails, an unsupported one, or one whose value is not a Boolean, is unsupported; all true is
`ok`. -/
def Verdict.ofChecked : List (Nat × SpecVal (Dyn Γ.I)) → Verdict
  | [] => .ok
  | (k, v) :: vs =>
    match SpecVal.bool Γ v with
    | .value true => Verdict.ofChecked vs
    | .value false | .undefined => .fails k
    | .unsupported w => .unsupported w

/-- A frame's set of locations: no constraint, a set, or unsupported. -/
inductive FrameVal (L : Type) where
  | none
  | some (ls : L → Prop)
  | unsupported (why : Why)

/-- **The `writes` frame of a call**, read in the state at the call `s`: the union of its entries'
sets of locations, a cell parameter's the locations its value names and a frame region's its
value, which an interpretation with no sets of locations declines.  An unsupported entry makes it
unsupported; else an undefined region leaves it no constraint. -/
def frameOf {M : Module.Raw env α} (D : Den Γ env α) (c : Invocation Γ M) (s : Γ.S) :
    FrameVal Γ.Loc :=
  match c.fn.contract.writes with
  | none => .none
  | some es =>
    let ctx : Ctx (Dyn Γ.I) Γ.S := ⟨c.vals, s, s, 0⟩
    let entry : FrameEntry env α → FrameVal Γ.Loc
      | .cell v =>
        match c.vals v with
        | some x => .some (Γ.refs x.1 x.2)
        | none => .unsupported .illTyped
      | .region r =>
        match D r ctx [] with
        | .value x =>
          match Γ.locTag with
          | some ⟨t, e⟩ => if h : x.1 = t then .some (cast e (h ▸ x.2)) else .unsupported .illTyped
          | none => .unsupported .declined
        | .undefined => .none
        | .unsupported w => .unsupported w
    let vs := es.toList.map entry
    match vs.findSome? (fun | .unsupported w => Option.some w | _ => Option.none) with
    | Option.some w => .unsupported w
    | Option.none =>
      if vs.any (fun | .none => true | _ => false) then .none
      else .some fun l => ∃ v ∈ vs, match v with | .some ls => ls l | _ => False

/-- Every location live at `s` and outside `ls` holds at `s'` what it held at `s`. -/
def FrameHolds (s s' : Γ.S) (ls : Γ.Loc → Prop) : Prop :=
  ∀ l, Γ.live s l → ¬ ls l → Γ.same l s s'

/-- **The `requires` clauses of a call**, in order, in the state at the call. -/
def preVerdict {M : Module.Raw env α} (D : Den Γ env α) (c : Invocation Γ M) (s : Γ.S) : Verdict :=
  Verdict.ofChecked Γ (c.fn.contract.requires.toList.zipIdx.map fun (k, i) =>
    (i, D k.region ⟨c.vals, s, s, 0⟩ []))

/-- **The checked `ensures` clauses of a call**, in order, from the state at the call `s` to the
state `s'` at an exit with the result `v`. -/
def postVerdict {M : Module.Raw env α} (D : Den Γ env α) (c : Invocation Γ M) (s s' : Γ.S)
    (v : Dyn Γ.I) : Verdict :=
  Verdict.ofChecked Γ ((c.fn.contract.ensures.toList.zipIdx.filter fun (k, _) => !k.free).map
    fun (k, i) => (i, D k.region ⟨c.vals, s, s', 0⟩ [v]))

open Classical in
/-- **How a function's body ends** at its exit with the value `v`, at site `p`, from the state at
the call `s` to `s'`: a value of another tag is ill-typed; then the checked `ensures` clauses in
order, then a defined function's `writes` frame. -/
noncomputable def exitEnd {M : Module.Raw env α} (D : Den Γ env α) (c : Invocation Γ M) (s s' : Γ.S)
    (p : Site) (v : Dyn Γ.I) : End (Dyn Γ.I) Γ.S :=
  if v.1 ≠ c.ret then .unsupported [] p .illTyped
  else match postVerdict Γ D c s s' v with
    | .fails k => .failed [] p (.ensures k)
    | .unsupported w => .unsupported [] p w
    | .ok =>
      match frameOf Γ D c s with
      | .none => .done v s'
      | .some ls => if FrameHolds Γ s s' ls then .done v s' else .failed [] p .frame
      | .unsupported w => .unsupported [] p w

/-- **The sort a universal ranges over**: the integers, or the strings. -/
inductive IndexSort where
  | int
  | str
  deriving DecidableEq

/-- The index tag of a universal of the sort. -/
@[reducible] def IndexSort.tag : IndexSort → Ty
  | .int => Γ.int
  | .str => Γ.str

/-- **The sort of a region from one index to the Booleans**, with its signature in the sort's
terms: integer or string, else none (integer first, where the two tags are one). -/
def IndexSort.of? (sig : List Ty × Ty) : Option {s : IndexSort // sig = ([s.tag Γ], Γ.bool)} :=
  if h : sig = ([Γ.int], Γ.bool) then some ⟨.int, h⟩
  else if h : sig = ([Γ.str], Γ.bool) then some ⟨.str, h⟩
  else none

/-- What a universal of the sort ranges over: the integers, by `ofInt`; the string carrier itself,
since `ofStr` is partial and a universal over the strings ranges over every one. -/
@[reducible] def IndexSort.Vals : IndexSort → Type
  | .int => Int
  | .str => Γ.I Γ.str

/-- An index of the sort as a value. -/
@[reducible] def IndexSort.val : (s : IndexSort) → s.Vals Γ → Dyn Γ.I
  | .int, i => ⟨Γ.int, Γ.ofInt i⟩
  | .str, x => ⟨Γ.str, x⟩

/-- The value of a strict or tolerant universal, from its body's value `f i` at each index `i`,
read as a truth value (`SpecVal.bool`).  An unsupported index, or one that is not a Boolean,
makes it unsupported; the strict universal is undefined unless the body is a Boolean at every
index, and is then the classical universal, so it owes its body's domain, a false assumption
included; the tolerant one is true unless some index is false, so it ignores an index where the
body is undefined. -/
noncomputable def quantVal (strict : Bool) {X : Type} (f : X → SpecVal (Dyn Γ.I)) : SpecVal Bool :=
  open Classical in
  if ∃ i, SpecVal.bool Γ (f i) = .unsupported .illTyped then .unsupported .illTyped
  else if ∃ i, SpecVal.bool Γ (f i) = .unsupported .declined then .unsupported .declined
  else if strict then
    if ∀ i, SpecVal.bool Γ (f i) = .value true ∨ SpecVal.bool Γ (f i) = .value false then
      .value (decide (∀ i, SpecVal.bool Γ (f i) = .value true))
    else .undefined
  else .value (decide (¬ ∃ i, SpecVal.bool Γ (f i) = .value false))

end

/-! ## Resolving a call -/

section
variable (Γ : Interp) (M : Module.Raw env α)

/-- `vs` as arguments of the tags `ts`, if they have them. -/
def Args.ofDyn? {I : Ty → Type} : (ts : List Ty) → List (Dyn I) → Option (Args I ts)
  | [], [] => some .nil
  | t :: ts, v :: vs =>
    if h : v.1 = t then (Args.ofDyn? ts vs).map (.cons (h ▸ v.2)) else none
  | _, _ => none

/-- What the closure with captures cell `cap` captured, in `s`: nothing for `0`. -/
def capsOf (s : Γ.S) (cap : Nat) : Option (List (Dyn Γ.I)) :=
  if cap = 0 then some [] else s.caps cap

/-- **The check of a closure**, in the state `s`: function `idx` exists and takes what the closure
with captures cell `cap` captured and then arguments of the tags `ts`, and returns `r`.  The
captures, if it does. -/
def callee (s : Γ.S) (ts : List Ty) (r : Ty) (idx cap : Nat) : Option (List (Dyn Γ.I)) :=
  match M.funcs[idx]?, capsOf Γ s cap with
  | some fn, some caps =>
    match Γ.sig fn with
    | some (ps, ret) =>
      match fitsCaps ps caps ts, Ty.decEq ret r with
      | isTrue _, isTrue _ => some caps
      | _, _ => none
    | none => none
  | _, _ => none

/-- **The call of function `idx`** with the captures cell `cap` and the arguments `args` of a call
at the signature `sig`, in the state `s`: the typed call it is, if the closure's check (`callee`)
passes, on what the closure captured and then the arguments. -/
def resolve (s : Γ.S) (sig : List Ty × Ty) (idx cap : Nat) (args : Payload (sig.1.map Γ.I)) :
    Option ((c : Invocation Γ M) ×' c.ret = sig.2) :=
  if h : idx < M.funcs.size then
    match hs : Γ.sig (M.funcs[idx]'h), callee Γ M s sig.1 sig.2 idx cap with
    | some (ps, r), some caps =>
      match Args.ofDyn? ps (caps ++ (Args.ofPayload sig.1 args).toList) with
      | some xs => if hr : r = sig.2 then some ⟨⟨idx, h, ps, r, hs, xs⟩, hr⟩ else none
      | none => none
    | _, _ => none
  else none

/-- The name of function `idx`, for a failed check of a closure: its number where there is no
such function, as the machine names it. -/
def fnName (idx : Nat) : Name := (M.funcs[idx]?.map (·.name)).getD (.num .base idx)

/-- Whether function `idx` is one the interpretation gives no signature: a call of it is
ill-typed, not a bad closure. -/
def sigless (idx : Nat) : Bool := (M.funcs[idx]?.map fun fn => (Γ.sig fn).isNone).getD false

end

/-! ## The values a state holds -/

section
variable (Γ : Interp)

/-- **The values reachable from `vs` in `s`**: themselves, what they are made of, the value of
every cell a reached ref names, and what every reached closure captured, as the machine reads its
captures (`capsOf`: nothing for captures cell `0`). -/
inductive Reach (s : Γ.S) (vs : List (Dyn Γ.I)) : Dyn Γ.I → Prop where
  | root {v} : v ∈ vs → Reach s vs v
  | part {v w} : Reach s vs v → Γ.parts v.1 v.2 w → Reach s vs w
  | cell {u r x} : Reach s vs ⟨Ty.ref u, r⟩ → s.cells (Ref.loc (σ := Run) r) = some x →
      Reach s vs x
  | caps {ts u g xs x} : Reach s vs ⟨Ty.fn ts u, g⟩ →
      capsOf Γ s (FnRef.captured (σ := Run) g) = some xs → x ∈ xs → Reach s vs x

/-- The cell `l` is named by a ref reachable from `vs` in `s`. -/
def ReachesCell (s : Γ.S) (vs : List (Dyn Γ.I)) (l : Nat) : Prop :=
  ∃ u r, Reach Γ s vs ⟨Ty.ref u, r⟩ ∧ Ref.loc (σ := Run) r = l

variable (M : Module.Raw env α)

/-- **A handle valid in `s`**: a ref names a live cell of its tag; a closure names a function of
the module that takes what it captured and then the closure's parameters, and returns its
result. -/
def HandleOK (s : Γ.S) : Dyn Γ.I → Prop
  | ⟨.app 0 [u], r⟩ => ∃ x, s.cells (Ref.loc (σ := Run) r) = some x ∧ x.1 = u
  | ⟨.app 1 [.list ts, u], g⟩ =>
    (callee Γ M s ts u (FnRef.idx (σ := Run) g) (FnRef.captured (σ := Run) g)).isSome
  | _ => True

/-- **A value valid in `s`**: every handle reachable from it is valid there. -/
def Valid (s : Γ.S) (v : Dyn Γ.I) : Prop := ∀ w, Reach Γ s [v] w → HandleOK Γ M s w

variable {Γ} in
/-- A handle: a ref or a closure. -/
def IsHandle (v : Dyn Γ.I) : Prop := (∃ u, v.1 = Ty.ref u) ∨ ∃ ts u, v.1 = Ty.fn ts u

/-- **A value that holds no handle** in `s`: nothing reachable from it is a ref or a closure, so it
grants access to no cell and no captures. -/
def NoHandle (s : Γ.S) (v : Dyn Γ.I) : Prop := ∀ w, Reach Γ s [v] w → ¬ IsHandle w

end

/-! ## Configurations -/

section

/-- **A rule paused in a body**: the operation's key, which names the rule's state type, its
shape, what is left of its tree, its tree on a state, which a jump to its `Again` runs, and what
the instruction gives it: its result's id (none for a terminator), its successors and its
regions. -/
structure Paused (Γ : Interp) (env : Env Unit) (α : Type) where
  key : Option (Nat × Array Ty)
  shape : Shape
  tree : Shape.CTree Γ.I Γ.W shape (Γ.StOf key)
  again : Γ.StOf key → Shape.CTree Γ.I Γ.W shape (Γ.StOf key)
  dst : Option ValId
  succs : Array Target.Raw
  regions : Array (Region env α)

/-- **A frame**: a body, the point of the instruction and the slot of the region it runs (none
for the activation's own body), its control point, its values, and the rule of its current
instruction, once started. -/
structure Frame (Γ : Interp) (env : Env Unit) (α : Type) where
  body : Array (Block env α)
  owner : Option (Point × Nat)
  point : Point
  vals : ValId → Option (Dyn Γ.I)
  run : Option (Paused Γ env α)

/-- **A configuration**: the frames, top first; the state at the call, which the entry-state
bracket reads; the current state; and the bracket's depth. -/
structure Conf (Γ : Interp) (env : Env Unit) (α : Type) where
  top : Frame Γ env α
  below : List (Frame Γ env α)
  entry : Γ.S
  now : Γ.S
  depth : Nat

end

section
variable (Γ : Interp) (M : Module.Raw env α)

/-- **What an activation runs**: a function's body, for the call `c` at the state `s`, or a
contract region. -/
inductive Root where
  | fn (c : Invocation Γ M) (s : Γ.S)
  | spec

/-- How a run ends. -/
abbrev Final : Type := End (Dyn Γ.I) Γ.S

end

section
variable {Γ : Interp} {M : Module.Raw env α}

/-- A reply that is not a completion, as its caller's end at the call site `cs`: a callee's end
one call site longer, as `End.lift` gives it; an unread contract the caller's own unsupported
end. -/
def Reply.lift {c : Invocation Γ M} (cs : Site) : Reply Γ M c → Option (Final Γ)
  | .ends o => o.lift cs
  | .unread w => some (.unsupported [] cs w)

end

section
variable {Γ : Interp} {M : Module.Raw env α}

/-- The function an activation's sites name. -/
def Root.name : Root Γ M → Name
  | .fn c _ => c.fn.name
  | .spec => .base

/-- Whether the activation runs a function's body. -/
def Root.isFn : Root Γ M → Bool
  | .fn .. => true
  | .spec => false

/-- The site of the top frame's point. -/
def Conf.site (root : Root Γ M) (a : Conf Γ env α) : Site :=
  ⟨root.name, (a.top :: a.below).reverse.filterMap (·.owner), a.top.point⟩

/-- The state the top frame reads: the state at the call inside the bracket. -/
def Conf.cur (a : Conf Γ env α) : Γ.S := if a.depth = 0 then a.now else a.entry

/-- The context a binder's body or a head invariant's region sees at `a`: the top frame's values,
both states and the bracket depth. -/
abbrev Conf.binderCtx (a : Conf Γ env α) : Ctx (Dyn Γ.I) Γ.S := ⟨a.top.vals, a.entry, a.now, a.depth⟩

/-- Whether `a` may make a call, a new cell, a new captures cell or a state havoc: in a function's
body, outside the bracket. -/
def Conf.direct (root : Root Γ M) (a : Conf Γ env α) : Bool := root.isFn && a.depth == 0

/-- The value of tag `t` that cell `l` holds in the state `a` reads, if it holds one. -/
def Conf.cell? (a : Conf Γ env α) (t : Ty) (l : Nat) : Option (Γ.I t) :=
  match a.cur.cells l with
  | some v => if h : v.1 = t then some (h ▸ v.2) else none
  | none => none

/-- `a` with the value `x` of tag `t` in cell `l` of the current state. -/
def Conf.store (a : Conf Γ env α) (t : Ty) (l : Nat) (x : Γ.I t) : Conf Γ env α :=
  { a with now := { a.now with cells := fun l' => if l' = l then some ⟨t, x⟩ else a.now.cells l' } }

/-- `a` with the top frame's rule continuing as `t`. -/
def Conf.resume (a : Conf Γ env α) (p : Paused Γ env α)
    (t : Shape.CTree Γ.I Γ.W p.shape (Γ.StOf p.key)) : Conf Γ env α :=
  { a with top := { a.top with run := some { p with tree := t } } }

/-- `a` with `v` bound to `d` in the top frame, past its current instruction. -/
def Conf.bindNext (a : Conf Γ env α) (d : ValId) (v : Dyn Γ.I) : Conf Γ env α :=
  { a with top := { a.top with
      vals := fun x => if x = d then some v else a.top.vals x
      point := ⟨a.top.point.label, a.top.point.count + 1⟩
      run := none } }

/-- What a frame's point holds: an instruction or the terminator. -/
inductive Code (env : Env Unit) (α : Type) where
  | insn (i : Instruction env α)
  | term (t : Terminator env α)

/-- The block of the frame's point. -/
def Frame.block? (f : Frame Γ env α) : Option (Block env α) :=
  f.body.find? (·.label = f.point.label)

/-- The instruction or terminator at the frame's point. -/
def Frame.code? (f : Frame Γ env α) : Option (Code env α) :=
  match f.block? with
  | none => none
  | some b =>
    if h : f.point.count < b.instrs.size then some (.insn b.instrs[f.point.count])
    else if f.point.count = b.instrs.size then some (.term b.term)
    else none

end

/-! ## Starting a rule -/

section
variable {I : Ty → Type}

/-- The curried function `f` of one operand per tag in `ts`, applied to `vs`, if they have those
tags. -/
def Fn.app? {X : Type} : (ts : List Ty) → Fn I X ts → List (Dyn I) → Option X
  | [], f, [] => some f
  | t :: ts, f, v :: vs => if h : v.1 = t then Fn.app? ts (f (h ▸ v.2)) vs else none
  | _, _, _ => none

/-- A wrapper of shape `s` applied to the operands `vs`, its declared operands and then its
variadic's, if they fit. -/
def Shape.app? {X : Type} (s : Shape) (f : Fn I (s.Var I X) s.args) (vs : List (Dyn I)) :
    Option X := do
  let ⟨ts, g⟩ ← uncurry s.args s.variadic f vs.length
  Fn.app? ts g vs

/-- `vs` as a payload of the tags `ts`, if they have them. -/
def payload? : (ts : List Ty) → List (Dyn I) → Option (Payload (ts.map I))
  | [], [] => some ()
  | [t], [v] => if h : v.1 = t then some (h ▸ v.2) else none
  | t :: t' :: ts, v :: vs =>
    if h : v.1 = t then (payload? (t' :: ts) vs).map fun p => (h ▸ v.2, p) else none
  | _, _ => none

/-- The value of `v` at its tag `t`. -/
abbrev Dyn.as {I : Ty → Type} (v : Dyn I) {t : Ty} (h : v.1 = t) : I t := h ▸ v.2

/-- A successor's index and payload. -/
def Exit.flat : {ps : List (List Ty)} → Exit I ps → Nat × List (Dyn I)
  | _, .here p => (0, p.toList)
  | _, .there e => ((Exit.flat e).1 + 1, (Exit.flat e).2)

/-- A rule's result, with its tag. -/
def Res.dyn : (o : Option Ty) → Res I o → Dyn I
  | some r, v => ⟨r, v⟩
  | none, v => nomatch v

end

section
variable {Γ : Interp}

/-- The tree of a pure wrapper's result: return it, or exit along the case it chose. -/
def pureTree {W S : Type} : (s : Shape) → s.Pure Γ.I → Shape.CTree Γ.I W s S
  | ⟨_, _, some _, _, _⟩, v => .ret v
  | ⟨_, _, none, _, _⟩, e => .stop (.jump (.exit e))

/-- The tree on a state of a rule that does not loop, which never runs. -/
def noAgain {W S : Type} (s : Shape) : S → Shape.CTree Γ.I W s S :=
  fun _ => semanticFailure "a rule that does not loop ran again"

/-- An operation's rule on the operands `vs`: its tree, and its tree on a state, a machine rule's
lifted. -/
def Op.begin {St : Type} (o : Op Γ.I Γ.W St) (vs : List (Dyn Γ.I)) :
    Option (Shape.CTree Γ.I Γ.W o.shape St × (St → Shape.CTree Γ.I Γ.W o.shape St)) :=
  match o.rule with
  | .machine (.pure f) => do pure (pureTree o.shape (← Shape.app? o.shape f vs), noAgain o.shape)
  | .machine (.sem f) => do pure (CTree.ofMachine (← Shape.app? o.shape f vs), noAgain o.shape)
  | .machine (.loop f again) => do
    let g ← Shape.app? o.shape again vs
    pure (CTree.ofMachine (← Shape.app? o.shape f vs), fun st => CTree.ofMachine (g st))
  | .own f => do pure (← Shape.app? o.shape f vs, noAgain o.shape)

/-- A machine instruction's paused rule: a tree of one request with the shape `s`, and no state. -/
def engine (s : Shape) (t : Shape.CTree Γ.I Γ.W s Empty) (dst : Option ValId) : Paused Γ env α :=
  ⟨none, s, t, noAgain s, dst, #[], #[]⟩

variable {M : Module.Raw env α}

/-- **The machine's instructions** as trees of one request, by what their names link to (`k`), on
the type arguments' tags `ts` and the operands `vs`: `refNew`, `refGet`, `refSet` and `callCode`.
None for an operation of the table. -/
def engineOp (k : LinkOp) (ts : List Ty) (dst : Option ValId) (vs : List (Dyn Γ.I)) :
    Option (Paused Γ env α) :=
  match k, ts, vs with
  | .refNew, [t], [v] =>
    if h : v.1 = t then
      some (engine ⟨[t], none, some (Ty.ref t), [], []⟩
        (.vis (.inl (.new t (Dyn.as v h))) fun o => .ret o) dst)
    else none
  | .refGet, [t], [v] =>
    if h : v.1 = Ty.ref t then
      some (engine ⟨[Ty.ref t], none, some t, [], []⟩
        (.vis (.inl (.get t (Ref.loc (σ := Run) (Dyn.as v h)))) fun o => .ret o) dst)
    else none
  | .refSet, [t], [c, v] =>
    if h : c.1 = Ty.ref t ∧ v.1 = t then
      some (engine ⟨[Ty.ref t, t], none, some Γ.unit, [], []⟩
        (.vis (.inl (.set t (Ref.loc (σ := Run) (Dyn.as c h.1)) (Dyn.as v h.2)))
          fun _ => .ret Γ.unitVal) dst)
    else none
  | .callCode, [.list ts, r], f :: args =>
    if h : f.1 = Ty.fn ts r then
      let g : FnRef Run (Ty.decodeList Run Γ.H ts) (Γ.I r) := Dyn.as f h
      match payload? (I := Γ.I) ts args with
      | some pay =>
        some (engine ⟨Ty.fn ts r :: ts, none, some r, [], []⟩
          (.vis (.inl (.call (ts, r) g.idx g.captured pay)) fun o => .ret o) dst)
      | none => none
    else none
  | _, _, _ => none

end

section
variable (Γ : Interp) (M : Module.Raw env α)

/-- The tags of an application's type arguments. -/
def tagsOf {ps : Array Kind} (ta : TypeArgs env ps) : Option (List Ty) :=
  ta.args.toList.mapM fun a => Γ.tag a.val

/-- **An application starts**, by what its operation's name links to (`Γ.index`): an operation's
rule, at the key of its position and its type arguments' tags, on the operands `args` read from
`vals`, with its result `dst`, its successors and its regions; or a machine instruction's
request. -/
def startApp {isig : InsnSig env} (vals : ValId → Option (Dyn Γ.I)) (dst : Option ValId)
    (r : InsnRef env isig) (ta : TypeArgs env isig.scope) (args : Array ValId)
    (succs : Array Target.Raw) (regions : Array (Region env α)) : Option (Paused Γ env α) := do
  let ts ← tagsOf Γ ta
  let vs ← args.toList.mapM vals
  match ← Γ.index r.name with
  | .impl i =>
    let o ← Γ.op (i, ts.toArray)
    let (t, again) ← o.begin vs
    pure ⟨some (i, ts.toArray), o.shape, t, again, dst, succs, regions⟩
  | k => engineOp (env := env) (α := α) k ts dst vs

/-- The value of a literal: the base's literals at the interpretation's tags, and a function's
code pointer, a closure of it with no captures at its signature.  A ghost has no meaning, nor a
string the interpretation's strings do not hold. -/
def const : Const → Option (Dyn Γ.I)
  | .unit => some ⟨Γ.unit, Γ.unitVal⟩
  | .bool b => some ⟨Γ.bool, Γ.ofBool b⟩
  | .int i => some ⟨Γ.int, Γ.ofInt i⟩
  | .float f => some ⟨Γ.float, Γ.ofFloat f⟩
  | .str s => (Γ.ofStr s).map (⟨Γ.str, ·⟩)
  | .func f => do
    let i ← M.funcs.findIdx? (·.name = f)
    let fn ← M.funcs[i]?
    let (ts, r) ← Γ.sig fn
    pure ⟨Ty.fn ts r, (⟨⟨i, 0, trivial⟩⟩ : FnRef Run (Ty.decodeList Run Γ.H ts) (Γ.I r))⟩
  | .ghost _ => none

end

/-- A string literal's value is the interpretation's string, where it holds one. -/
theorem const_str {Γ : Interp} {M : Module.Raw env α} {s : String} {v : Dyn Γ.I} :
    const Γ M (.str s) = some v ↔ ∃ x, Γ.ofStr s = some x ∧ v = ⟨Γ.str, x⟩ := by
  simp only [const, Option.map_eq_some_iff]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-! ## Deterministic steps -/

section
variable {Γ : Interp} {M : Module.Raw env α}

/-- **A transfer of the top frame along `k`**, its bound arguments read from the frame and then
the payload `pay`: to a block of the body, with its parameters bound, or out of the body, where
`out` says what its exit with a value does. -/
def Conf.transfer (a : Conf Γ env α) (bad : Final Γ)
    (out : Dyn Γ.I → Trace.Config (Conf Γ env α) (Final Γ))
    (k : Target.Raw) (pay : List (Dyn Γ.I)) : Trace.Config (Conf Γ env α) (Final Γ) :=
  match k.args.toList.mapM a.top.vals with
  | none => .ended bad
  | some bound =>
    if k.label = Label.exit then
      match bound ++ pay with
      | [v] => out v
      | _ => .ended bad
    else
      match a.top.body.find? (·.label = k.label) with
      | none => .ended bad
      | some b =>
        match bindParams a.top.vals b.params (bound ++ pay) with
        | none => .ended bad
        | some vals =>
          .running { a with top := { a.top with point := ⟨b.label, 0⟩, vals, run := none } }

variable (Γ) in
/-- **The exit of the top body with the value `v`**: a region's resumes the rule that ran it with
`v` (if the region's result has `v`'s tag); the activation's is the function's exit obligations,
or a contract region's value. -/
noncomputable def Conf.exit (D : Den Γ env α) (root : Root Γ M) (a : Conf Γ env α) (v : Dyn Γ.I) :
    Trace.Config (Conf Γ env α) (Final Γ) :=
  let bad : Final Γ := .unsupported [] (a.site root) .illTyped
  match a.below with
  | [] =>
    match root with
    | .fn c s => .ended (exitEnd Γ D c s a.now (a.site root) v)
    | .spec => .ended (.done v a.now)
  | f :: rest =>
    match f.run with
    | some p =>
      match p.tree with
      | .vis (.inl (.region slot _)) k =>
        if h : v.1 = (p.shape.regions.get slot).2 then
          .running { a with
            top := { f with run := some { p with tree := k (Dyn.as v h) } }
            below := rest }
        else .ended bad
      | _ => .ended bad
    | none => .ended bad

variable (Γ) in
/-- **The deterministic step** of `a`, if its next step makes no choice: `none` at a choice, a new
cell, a new captures cell, a request for any value or any world, and a call whose `requires`
clauses hold, where `Step` takes the choice or the call reading's reply, when there is one. -/
noncomputable def Conf.det (D : Den Γ env α) (root : Root Γ M) (a : Conf Γ env α) :
    Option (Trace.Config (Conf Γ env α) (Final Γ)) :=
  open Classical in
  let site := a.site root
  let ended (e : Final Γ) : Option (Trace.Config (Conf Γ env α) (Final Γ)) := some (.ended e)
  let ill := ended (.unsupported [] site .illTyped)
  let declined := ended (.unsupported [] site .declined)
  let badCell (l : Nat) := ended (.failed [] site (.fault (.badCell l)))
  let badCall (idx : Nat) := ended (.failed [] site (.fault (.badCall (fnName M idx))))
  let choice (P : Prop) := if P then none else declined
  match a.top.run with
  | none =>
    match a.top.code? with
    | none => ill
    | some (.insn (.const _ d c)) =>
      match const Γ M c with
      | some v => some (.running (a.bindNext d.id v))
      | none => ill
    | some (.insn ins@(.apply _ d r ta args succs regions)) =>
      if ins.isLoopInvariant then
        some (.running (a.bindNext d.id ⟨Γ.unit, Γ.unitVal⟩))
      else
        match startApp Γ a.top.vals (some d.id) r ta args succs regions with
        | some p => some (.running { a with top := { a.top with run := some p } })
        | none => ill
    | some (.term (.apply _ r ta args succs regions)) =>
      match startApp Γ a.top.vals none r ta args succs regions with
      | some p => some (.running { a with top := { a.top with run := some p } })
      | none => ill
  | some p =>
    match p.tree with
    | .ret x =>
      match p.dst with
      | some d => some (.running (a.bindNext d (Res.dyn p.shape.ret x)))
      | none => ill
    | .stop (.jump (.exit e)) =>
      match p.succs[(Exit.flat e).1]? with
      | some k =>
        some (a.transfer (.unsupported [] site .illTyped) (a.exit Γ D root) k (Exit.flat e).2)
      | none => ill
    | .stop (.jump (.again s)) => some (.running (a.resume p (p.again s)))
    | .stop (.fault f) => ended (End.ofFault site f)
    | .choose _ => none
    | .update f =>
      if a.direct root then
        let r := f a.now.world
        some (.running ({ a with now := { a.now with world := r.1 } }.resume p r.2))
      else
        let r := f a.cur.world
        if r.1 = a.cur.world then some (.running (a.resume p r.2)) else declined
    | .vis (.inl (.region slot args)) _ =>
      match p.regions[slot.val]? with
      | none => ill
      | some r =>
        match r.blocks[0]? with
        | none => ill
        | some b =>
          match bindParams a.top.vals b.params args.toList with
          | none => ill
          | some vals =>
            some (.running { a with
              top := ⟨r.blocks, some (a.top.point, slot.val), ⟨b.label, 0⟩, vals, none⟩
              below := a.top :: a.below })
    | .vis (.inl (.call sig idx cap args)) _ =>
      if !a.direct root then declined
      else if sigless Γ M idx then ill
      else
        match resolve Γ M a.now sig idx cap args with
        | none => badCall idx
        | some ⟨c, _⟩ =>
          match preVerdict Γ D c a.now with
          | .ok => none
          | .fails k => ended (.failed [] site (.requires k))
          | .unsupported w => ended (.unsupported [] site w)
    | .vis (.inl (.new _ _)) _ =>
      if !a.direct root then declined else choice (∃ l, Γ.fresh a.now l)
    | .vis (.inl (.get t l)) k =>
      match a.cell? t l with
      | some v => some (.running (a.resume p (k v)))
      | none => badCell l
    | .vis (.inl (.set t l x)) k =>
      if !a.direct root then declined
      else
        match a.cell? t l with
        | some _ => some (.running ((a.store t l x).resume p (k ())))
        | none => badCell l
    | .vis (.inl (.modify t l g)) k =>
      if !a.direct root then declined
      else
        match a.cell? t l with
        | some v => some (.running ((a.store t l (g v)).resume p (k ())))
        | none => badCell l
    | .vis (.inl (.bind t _ sig idx cap)) _ =>
      if !a.direct root then declined
      else if sigless Γ M idx then ill
      else
        match callee Γ M a.now (t :: sig.1) sig.2 idx cap with
        | some _ => choice (∃ j, Γ.freshCaps a.now j)
        | none => badCall idx
    | .vis (.inr q) k =>
      match q, k with
      | .quant slot strict, k =>
        match IndexSort.of? Γ (p.shape.regions.get slot) with
        | some ⟨s, hs⟩ =>
          match p.regions[slot.val]? with
          | none => ill
          | some r =>
            match quantVal Γ strict (fun x : s.Vals Γ => D r a.binderCtx [s.val Γ x]) with
            | .value b =>
              some (.running (a.resume p (k (Dyn.as ⟨Γ.bool, Γ.ofBool b⟩
                (congrArg Prod.snd hs).symm))))
            | .undefined => ended (.failed [] site .domain)
            | .unsupported w => ended (.unsupported [] site w)
        | none => ill
      | .any t, _ => choice (∃ v, NoHandle Γ a.cur ⟨t, v⟩)
      | .eq _ x y, k => some (.running (a.resume p (k (decide (x = y)))))
      | .atEntry true, k => some (.running { a.resume p (k ()) with depth := a.depth + 1 })
      | .atEntry false, k =>
        if a.depth = 0 then ill else some (.running { a.resume p (k ()) with depth := a.depth - 1 })
      | .locs t v l, k =>
        match Γ.locTag with
        | some ⟨t', e⟩ =>
          if h : t' = l then some (.running (a.resume p (k (h ▸ cast e.symm (Γ.refs t v)))))
          else ill
        | none => declined
      | .anyState, _ =>
        if !a.direct root then declined else choice (∃ w, Γ.havoc a.now.world w)

end

/-! ## The relation -/

section
variable (Γ : Interp) (M : Module.Raw env α)

/-- **One step** of an activation running `root`, whose clauses `D` reads and whose calls `C`
reads: the deterministic step, or a choice.  `any` answers a value that holds no handle in the
state the top frame reads. -/
inductive Step (D : Den Γ env α) (C : Calls Γ M) (root : Root Γ M) :
    Conf Γ env α → Trace.Config (Conf Γ env α) (Final Γ) → Prop where
  | det {a x} : a.det Γ D root = some x → Step D C root a x
  | choose {a p k} (n : Nat) : a.top.run = some p → p.tree = .choose k →
      Step D C root a (.running (a.resume p (k n)))
  | new {a p t v k} (l : Nat) : a.top.run = some p → p.tree = .vis (.inl (.new t v)) k →
      root.isFn = true → a.depth = 0 → Γ.fresh a.now l →
      Step D C root a (.running ({ a with now := { a.now with
        cells := fun l' => if l' = l then some ⟨t, v⟩ else a.now.cells l' } }.resume p
          (k (⟨⟨l, trivial⟩⟩ : Ref Run (Γ.I t)))))
  | bind {a p t v sig idx cap k caps} (j : Nat) :
      a.top.run = some p → p.tree = .vis (.inl (.bind t v sig idx cap)) k → root.isFn = true →
      a.depth = 0 → callee Γ M a.now (t :: sig.1) sig.2 idx cap = some caps →
      Γ.freshCaps a.now j →
      Step D C root a (.running ({ a with now := { a.now with
        caps := fun j' =>
          if j' = j then some (caps ++ [(⟨t, v⟩ : Dyn Γ.I)]) else a.now.caps j' } }.resume
          p (k (⟨⟨idx, j, trivial⟩⟩ : FnRef Run (sig.1.map Γ.I) (Γ.I sig.2)))))
  | any {a p t k} (v : Γ.I t) : a.top.run = some p → p.tree = .vis (.inr (.any t)) k →
      NoHandle Γ a.cur ⟨t, v⟩ → Step D C root a (.running (a.resume p (k v)))
  | anyState {a p k} (w : Γ.W) : a.top.run = some p → p.tree = .vis (.inr .anyState) k →
      root.isFn = true → a.depth = 0 → Γ.havoc a.now.world w →
      Step D C root a (.running ({ a with now := { a.now with world := w } }.resume p (k ())))
  | call {a p sig idx cap args k c hc} (o : Reply Γ M c) :
      a.top.run = some p → p.tree = .vis (.inl (.call sig idx cap args)) k → root.isFn = true →
      a.depth = 0 →
      resolve Γ M a.now sig idx cap args = some ⟨c, hc⟩ →
      preVerdict Γ D c a.now = .ok → C c a.now o →
      Step D C root a (match o with
        | .ends (.done v s') => .running ({ a with now := s' }.resume p (k (Dyn.as ⟨c.ret, v⟩ hc)))
        | .ends (.failed via q cause) => .ended (.failed (a.site root :: via) q cause)
        | .ends (.unsupported via q w) => .ended (.unsupported (a.site root :: via) q w)
        | .ends (.blocked q) => .ended (.blocked q)
        | .unread w => .ended (.unsupported [] (a.site root) w))

/-- **A run** of an activation: the configurations and ends it reaches. -/
abbrev Run (D : Den Γ env α) (C : Calls Γ M) (root : Root Γ M) (a : Conf Γ env α)
    (x : Trace.Config (Conf Γ env α) (Final Γ)) : Prop :=
  Trace.Reach (Step Γ M D C root) a x

end

/-! ## Starting an activation -/

section
variable {Γ : Interp} {M : Module.Raw env α}

/-- **The start of a call's activation** at the state `s`: the function's entry block, its
parameters bound to the arguments.  None for an extern. -/
def Conf.start? (c : Invocation Γ M) (s : Γ.S) : Option (Conf Γ env α) :=
  match c.fn.blocks[0]? with
  | none => none
  | some b =>
    (bindParams (fun _ => none) b.params c.args.toList).map fun vals =>
      ⟨⟨c.fn.blocks, none, ⟨b.label, 0⟩, vals, none⟩, [], s, s, 0⟩

/-- **The start of a contract region's run** on `args`, in the context `ctx`, at its bracket
depth. -/
def Conf.region? (r : Region env α) (ctx : Ctx (Dyn Γ.I) Γ.S) (args : List (Dyn Γ.I)) :
    Option (Conf Γ env α) :=
  match r.blocks[0]? with
  | none => none
  | some b =>
    (bindParams ctx.vals b.params args).map fun vals =>
      ⟨⟨r.blocks, none, ⟨b.label, 0⟩, vals, none⟩, [], ctx.entry, ctx.now, ctx.depth⟩

end

/-! ## Monotonicity in the call reading -/

section
variable {Γ : Interp} {M : Module.Raw env α} {D : Den Γ env α} {root : Root Γ M}

/-- A step under a call reading is a step under any wider one. -/
theorem Step.mono {C C' : Calls Γ M} (h : ∀ c s o, C c s o → C' c s o) {a x}
    (hs : Step Γ M D C root a x) : Step Γ M D C' root a x := by
  cases hs with
  | det h₁ => exact .det h₁
  | choose n h₁ h₂ => exact .choose n h₁ h₂
  | new l h₁ h₂ h₃ h₄ h₅ => exact .new l h₁ h₂ h₃ h₄ h₅
  | bind j h₁ h₂ h₃ h₄ h₅ h₆ => exact .bind j h₁ h₂ h₃ h₄ h₅ h₆
  | any v h₁ h₂ h₃ => exact .any v h₁ h₂ h₃
  | anyState w h₁ h₂ h₃ h₄ h₅ => exact .anyState w h₁ h₂ h₃ h₄ h₅
  | call o h₁ h₂ h₃ h₄ h₅ h₆ h₇ => exact .call o h₁ h₂ h₃ h₄ h₅ h₆ (h _ _ _ h₇)

/-- A run to a configuration, then a run from it. -/
theorem Run.trans {C : Calls Γ M} {a a' : Conf Γ env α} {x}
    (h : Run Γ M D C root a (.running a')) (h' : Run Γ M D C root a' x) : Run Γ M D C root a x := by
  generalize hy : (Trace.Config.running a' : Trace.Config (Conf Γ env α) (Final Γ)) = y at h
  induction h with
  | refl => cases hy; exact h'
  | ended => cases hy
  | cons hs _ ih => exact .cons hs (ih hy)

/-- **The relation is monotone in the call reading**: a run under a call reading is a run under
any wider one. -/
theorem Run.mono {C C' : Calls Γ M} (h : ∀ c s o, C c s o → C' c s o) {a x}
    (hr : Run Γ M D C root a x) : Run Γ M D C' root a x := by
  induction hr with
  | refl s => exact .refl s
  | ended hs => exact .ended (hs.mono h)
  | cons hs _ ih => exact .cons (hs.mono h) ih

end

end

end Strata.Dyn.ContractSem
