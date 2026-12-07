/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Pivot.Elab
public import StrataDyn.Lower.Convert.Reading

set_option autoImplicit false

/-!
# The Core fold of a region of the pivot

A region is read with the conversion's meaning algebra (`Convert.Domain`: what it needs, by kind,
and the sites of its assumptions; and its value), one pass over each tree of blocks:

* a block one edge enters is read in the arm that enters it (`Arm.nest`), its parameters bound to
  the arm's expressions, on the caller's path (a test or a downcast before it decides its guards);
* a block several edges enter is a **helper**: read once, over its scope as parameters, each
  projection not a constant a Core function (its domain by kind, its value), called at each
  edge, less what the edge's path decides;
* a value bound in a tree and read twice there (by the Core form: an operation's guard too,
  `Rhs.reads`), or a nested block's parameter read twice, if it is bound to more than a variable or
  a literal, **cuts** the tree: the rest is a helper taking that value and what else it reads, so
  no expression is copied but a binder's capture, stated at each read in its body, where Core's
  checks of a call need what it is; in a helper a branch's condition that two projections test is
  a function of its own (`$test`), so it is stated once.

A helper's call applies each of its function projections (at most four: three kinds, its value)
to every argument, so Core's size stays linear in the module plus the helpers'
interfaces, but for a binder's captures times their reads; a checked clause whose value applies its
domain checks the value alone (`subsumes`).

The reading is linear in the tree and its helpers' parameters: one state (`WState`) threaded
through a branch's arms and cut back after each; the reads counted once (`Body.counts`); a cut's
parameter found at the first read of a value from outside it (`WState.lookup`).  A known bound:
cutting back copies the state's shared arrays, so on a long chain of tests (oracles' guards family)
the peak memory grows faster (about 9 to 137 MB from 400 to 1,600 tests, interpreted).
-/

namespace Strata.Dyn.Pivot

@[expose] public section

open Lambda Convert

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {α : Type}

/-- What a region's reading is, constant over it. -/
structure RdCtx (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] (α : Type) where
  /-- Each value's Core local, by its id. -/
  nameOf : ValId → String
  /-- The unit's Core value. -/
  unit : Expr
  /-- The annotation of the instruction at a point of the function. -/
  info : Label → Nat → α
  source : Bool := false
  checked : Bool := false
  inBinder : Bool := false

/-- The path to a point: the tests taken and the downcasts and guards taken as known, each once
(`Seen`). -/
structure Path where
  tested : Seen (Expr × Bool) := {}
  assumed : Seen Expr := {}

def Path.testing (p : Path) (c : Expr) (holds : Bool) : Path := { p with tested := p.tested.push (c, holds) }
/-- Whether the path decides `g`: tested, assumed, or its datatype has one constructor. -/
def Path.decides (p : Path) (g : Guard) : Bool :=
  p.tested.contains (g.holds, true) || p.assumed.contains g.holds || g.others == some []
def Path.decided (R : RdCtx env α) (p : Path) (kind : Core.AssertKind) (c : Expr) : Bool :=
  p.tested.contains (c, true) || (p.assumed.contains c && (!R.source || kind == .fault))

/-- A projection of a helper at its call: a constant, one of its arguments, or a function. -/
inductive Proj where
  | const (e : Expr)
  | param (i : Nat)
  | call (f : String)

/-- A helper as its callers read it: its inputs' sorts, each kind's domain, its value (none if it
never returns), its sites. -/
structure Helper (α : Type) where
  ins : List Srt
  sort : Srt
  conds : List (Core.AssertKind × Proj)
  value : Option Proj
  sites : Array (Role × α)
  called : Array Nat

/-- A helper's Core function: always with a body, never with axioms or preconditions; of a
Boolean value, the functions of its domain its body applies (`helperOf`). -/
structure HelperFn where
  name : String
  inputs : List (Core.CoreIdent × Srt)
  output : Srt
  body : Expr
  applies : Option (List String) := none

/-- The helper as Core declares it. -/
def HelperFn.toFunction (h : HelperFn) : Core.Function :=
  { name := ident h.name, inputs := h.inputs, output := h.output, body := some h.body, axioms := [] }

/-- What the fold makes besides a value: the helpers, in call order (each after those it calls). -/
abbrev FM := StateT (Array HelperFn) M

/-- A cut's frame: the level its own values start at, and its parameters by level, each with its
argument as the frame around it reads it, a value from below `base` taken at its first read. -/
structure Frame where
  base : Nat
  params : Std.HashMap Nat (Slot × Expr) := {}

/-- What a region's reading carries: its shared blocks' helpers, and along a tree, cut back after
each arm of a branch, its scope by level (a position's distance from the scope's end). -/
structure WState (α : Type) where
  helpers : Std.HashMap Nat (Helper α) := {}
  vals : Array Bound := #[]
  slots : Array Slot := #[]
  frames : Array Frame := #[]
  pending : Std.HashMap Nat (Slot × Expr) := {}
  path : Path := {}
  counts : Std.HashMap ValId Nat := {}
  helper : Bool := false

/-- A region's reading. -/
abbrev WM (α : Type) := StateT (WState α) FM

/-- The positions a capture list reads. -/
def Caps.idxs {Γ : Scope} : {cs : List Slot} → Caps Γ cs → List Nat
  | _, .nil => []
  | _, .cons x xs => x.idx :: xs.idxs

/-- The positions a binder's triggers read. -/
def Triggers.idxs {sort : Srt} {Γ : Scope} : Triggers env sort Γ → List Nat
  | .nil => []
  | .cons _ _ _ _ actuals rest => actuals.idxs ++ rest.idxs

/-- The positions an instruction reads. -/
def Rhs.idxs {Γ : Scope} : Rhs env Γ → List Nat
  | .lit _ => []
  | .read _ x => [x.val]
  | .op _ _ site => (Sig.Args.operands site).map (·.val)
  | .check _ _ c | .assume _ _ c | .guard _ _ c => [c.idx]
  | .quant _ _ _ _ _ _ actuals triggers => actuals.idxs ++ triggers.idxs

/-- `f` folded over each local `e` reads, its name and its sort, in order. -/
def foldLocals {β : Type} (f : β → String → Option Srt → β) : β → Expr → β
  | acc, .fvar _ y ty => f acc y.name ty
  | acc, .abs _ _ _ e => foldLocals f acc e
  | acc, .quant _ _ _ _ t e => foldLocals f (foldLocals f acc t) e
  | acc, .app _ g e | acc, .eq _ g e => foldLocals f (foldLocals f acc g) e
  | acc, .ite _ c t e => foldLocals f (foldLocals f (foldLocals f acc c) t) e
  | acc, _ => acc

/-- How many times the form an operation emits reads each position of its site, by position: its
operands as variables of a name of their own (`opTypedAt`'s). -/
def readCounts {sig : Sig} {n : Nat} (sortAt : Nat → Srt) (o : Op env sig)
    (site : sig.Args env (Fin n)) (τ : Srt) : Std.HashMap String Nat :=
  (o.emit τ (operandVars sortAt site)).exprs.foldl (foldLocals fun acc x _ => acc.insert x (acc.getD x 0 + 1)) {}

/-- The positions an instruction's Core form reads, each as often as it reads it: an operation's
by its emitted form, whose guard may read an operand its value reads (`readCounts`). -/
def Rhs.reads {Γ : Scope} (t : Srt) : Rhs env Γ → List Nat
  | .op _ o site => let c := readCounts Γ.sortAt o site t
    ((Sig.Args.operands site).map (·.val)).eraseDups.flatMap fun j => .replicate (c.getD s!"$operand{j}" 0) j
  | rhs => rhs.idxs

/-- One more read of the position `i` of the scope whose reads by level are `c`. -/
def bump (c : Array Nat) (i : Nat) : Array Nat := c.modify (c.size - 1 - i) (· + 1)

mutual
/-- **How often a tree reads each value it binds**, its nested blocks' reads included: `c`
counts the reads of the scope by level, as long as it is, and `m` holds the values whose scope has
ended. -/
def Body.counts {G : Array Iface} {s : Srt} : {Γ : Scope} → Body env G s Γ → Array Nat →
    Std.HashMap ValId Nat → Array Nat × Std.HashMap ValId Nat
  | _, .bind v t rhs rest, c, m =>
    let (c, m) := rest.counts (((rhs.reads t).foldl bump c).push 0) m
    (c.pop, m.insert v (c.back?.getD 0))
  | _, .skip rest, c, m => rest.counts c m
  | _, .exit x, c, m => x.counts c m

/-- The reads of an exit and its arms. -/
def Exit.counts {G : Array Iface} {s : Srt} : {Γ : Scope} → Exit env G s Γ → Array Nat →
    Std.HashMap ValId Nat → Array Nat × Std.HashMap ValId Nat
  | _, .jump a, c, m => a.counts c m
  | _, .branch x t f, c, m => let (c, m) := t.counts (bump c x.idx) m; f.counts c m
  | _, .unreachable, c, m => (c, m)

/-- The reads of an arm: its operands, and a nested block's, its parameters' counted. -/
def Arm.counts {G : Array Iface} {s : Srt} : {Γ : Scope} → Arm env G s Γ → Array Nat →
    Std.HashMap ValId Nat → Array Nat × Std.HashMap ValId Nat
  | _, .ret v, c, m => (bump c v.idx, m)
  | _, .go e, c, m => ((e.args.idxs ++ e.caps.idxs).foldl bump c, m)
  | _, .nest _ formals args body, c, m =>
    let n := c.size
    let (c, m) := body.counts (formals.foldl (fun c _ => c.push 0) (args.idxs.foldl bump c)) m
    let m := formals.zipIdx.foldl (init := m) fun m (sl, j) => match sl.src with
      | .value p => m.insert p (c.getD (n + j) 0)
      | _ => m
    (c.take n, m)
end

/-- Whether an expression reads no local. -/
def closed (e : Expr) : Bool := foldLocals (fun _ _ _ => false) true e

/-- Whether an expression reads the local `x`. -/
def reads (x : String) (e : Expr) : Bool := foldLocals (fun b y _ => b || y == x) false e

/-- Whether an expression is a variable or a literal, which a use may copy. -/
def atomic : Expr → Bool
  | .fvar .. | .const .. => true
  | _ => false

/-- The Core name of a slot as a helper's parameter. -/
def paramName (nameOf : ValId → String) : Slot → String
  | { src := .value v, .. } => nameOf v
  | { src := .state n false, .. } => stateVarLocal n
  | { src := .state n true, .. } => stateVarLocal n ++ "$atCall"
  | { src := .result, .. } => outputName

/-- A helper's parameters, of the slots it takes: their Core names, sorts and variables. -/
structure Params where
  names : List String
  ins : List Srt
  vars : List Expr

/-- The parameters of the slots `slots`. -/
def paramsOf (nameOf : ValId → String) (slots : List Slot) : Params :=
  let names := slots.map (paramName nameOf)
  let ins := slots.map (·.sort)
  { names, ins, vars := (names.zip ins).map fun (n, ty) => var { name := n, ty } }

/-- The domain and value a helper gives at `args`. -/
def Helper.at (h : Helper α) (args : Array Expr) : M (Domain α × Option Bound) := do
  let get : Proj → M Expr
    | .const e => pure e
    | .param i => found "a helper's argument" args[i]?
    | .call f => pure (applySorted f h.ins .bool args.toList)
  let conds ← h.conds.mapM fun (k, p) => return (k, ← get p)
  let value ← h.value.mapM fun p => return ({ expr := ← match p with
    | .call f => pure (applySorted f h.ins h.sort args.toList)
    | p => get p } : Bound)
  return ({ conds, sites := h.sites, calls := h.called }, value)

/-- **A helper**, named `pfx$name`, over the parameters `ps`, whose reading over them is
`(d, v)`: each projection a function unless it is a constant or a parameter. -/
def helperOf (pfx : String) (s : Srt) (name : String) (ps : Params)
    (d : Domain α) (v : Option Bound) : FM (Helper α) := do
  let base := s!"{pfx}${name}"
  let inputs := (ps.names.zip ps.ins).map fun (n, ty) => (ident n, ty)
  let distinct : Std.HashSet String := .ofList ps.names
  unless distinct.size == ps.names.length do fail (.internal "a helper's parameters share a name")
  -- A Boolean value is its domain and its value; another's function is its value alone, and each
  -- call asserts its domain's own functions first.
  let emit (suffix : String) (out : Srt) (e : Expr) (guard : List (Core.AssertKind × Expr) := [])
      (applies : Option (List String) := none) : FM Proj :=
    let param := if atomic e then ps.vars.findIdx? (· == e) else none
    match param with
    | some i => pure (.param i)
    | none => if atomic e && closed e then pure (.const e) else do
      let f := s!"{base}${suffix}"
      let body := if out == .bool then conj (guard.foldl (conj · ·.2) (boolLit true)) e else e
      modify (·.push { name := f, inputs, output := out, body
                       applies := if out == .bool then applies else none })
      pure (.call f)
  let conds ← d.conds.mapM fun (k, e) => return (k, ← emit k.word .bool e)
  -- The value's guard applies the domain's functions, never restates their bodies.
  let applied : Proj → M Expr
    | .const e => pure e
    | .param i => found "a helper's parameter" ps.vars[i]?
    | .call f => pure (applySorted f ps.ins .bool ps.vars)
  let guard ← conds.mapM fun (k, proj) => return (k, ← applied proj)
  let domain := conds.filterMap fun
    | (_, .call g) => some g
    | _ => none
  let value ← v.mapM fun b => emit "value" s b.expr guard domain
  return { ins := ps.ins, sort := s, conds, value, sites := d.sites, called := d.calls }

/-- **A binder as an expression**, of the index `name` of the sort `sort`: its body's needs
quantified, each part of its domain owed at every index; a free binder's value holds where its
body is defined. -/
def quantify (free : Bool) (name : String) (sort : Srt) (needs : Domain α) (ret : Option Bound)
    (triggers : List Expr) : Domain α × Bound :=
  let x : TypedVar := { name, ty := sort }
  let groups := triggers.map triggerGroup
  let trigger := if groups.isEmpty then Lambda.LExpr.noTrigger dynLoc else closeVar x (triggersOf groups)
  let bind (e : Expr) : Expr := .quant dynLoc .all name (some sort) trigger (closeVar x e)
  let value := (ret.map (·.expr)).getD (boolLit false)
  if free then ({ (Domain.top : Domain α) with sites := needs.sites },
    { expr := bind (implies needs.defined value) })
  else ({ conds := needs.conds.map fun (k, p) => (k, if p == boolLit true then p else bind p)
          sites := needs.sites }, { expr := bind value })

/-- A literal's expression, or why it has none. -/
def litExpr (k : Const) : M Expr :=
  match k with
  | .func _ => pure (boolLit false)  -- a callee: only a call reads it, by its constant
  | k => literal (env := env) k

/-- The value at the level `l` as the cuts below the `f`th read it: bound inside the innermost,
else its parameter, taken at the first read with its argument as the cut around it reads it. -/
def WState.lookup (nameOf : ValId → String) (st : WState α) (l : Nat) : Nat → M (Bound × WState α)
  | 0 => return (← found "a value of the scope" st.vals[l]?, st)
  | f + 1 => do
    let fr ← found "a cut's frame" st.frames[f]?
    if l ≥ fr.base then return (← found "a value of the scope" st.vals[l]?, st)
    let sl ← found "a local of the scope" st.slots[l]?
    let x : Bound := { expr := var { name := paramName nameOf sl, ty := sl.sort } }
    if fr.params.contains l then return (x, st)
    let (outer, st) ← st.lookup nameOf l f
    return (x, { st with frames := st.frames.modify f fun fr =>
      { fr with params := fr.params.insert l (sl, outer.expr) } })

/-- The value at the position `i` of the scope (`WState.lookup`). -/
def look (R : RdCtx env α) (i : Nat) : WM α Bound := do
  let st ← get
  unless i < st.vals.size do fail (.internal "a lookup of a position of the scope out of range")
  let (b, st) ← st.lookup R.nameOf (st.vals.size - 1 - i) st.frames.size
  set st; pure b

/-- The state with the values `vs` of the slots `sl` bound, each that the tree reads twice and
is more than a variable or a literal to be cut at (`pending`). -/
def WState.bindAll (st : WState α) (vs : Array Bound) (sl : Array Slot) : WState α :=
  let n := st.vals.size
  let pending := (vs.zip sl).zipIdx.foldl (init := st.pending) fun m ((b, sl), j) =>
    match sl.src with
    | .value v => if st.counts.getD v 0 ≥ 2 && !atomic b.expr then m.insert (n + j) (sl, b.expr) else m
    | _ => m
  { st with vals := st.vals ++ vs, slots := st.slots ++ sl, pending }

/-- Whether a read of the positions `is` of the scope is a value to cut at. -/
def WState.cutsAt (st : WState α) (is : List Nat) : Bool :=
  is.any fun i => i < st.vals.size && st.pending.contains (st.vals.size - 1 - i)

/-- The state cut back to `n` values, `nt` tests and `na` assumptions, nothing to cut at. -/
def WState.cutBack (st : WState α) (n nt na : Nat) : WState α :=
  { st with vals := st.vals.take n, slots := st.slots.take n, pending := {}
            path := { tested := st.path.tested.take nt, assumed := st.path.assumed.take na } }

/-- **A cut**: `act` read as the helper `name`, from no path, over the values to cut at (`pending`)
and what else it reads; at its arguments, its value and its domain less what the path decides. -/
def cut (R : RdCtx env α) (pfx : String) (s : Srt) (name : String)
    (act : WM α (Domain α × Option Bound)) : WM α (Domain α × Option Bound) := do
  let path ← modifyGet fun st =>
    let fr : Frame := { base := st.vals.size, params := st.pending }
    (st.path, { st with path := {}, pending := {}, frames := st.frames.push fr })
  let (d, v) ← act
  let fr ← modifyGet fun st => (st.frames.back?.getD { base := 0 }, { st with frames := st.frames.pop, path })
  let ps := fr.params.toList.mergeSort (fun a b => a.1 ≤ b.1)
  let h ← helperOf pfx s name (paramsOf R.nameOf (ps.map (·.2.1))) d v
  let (d, v) ← h.at (ps.toArray.map (·.2.2))
  return (d.deciding (Path.decided R path), v)

/-- **A branch's condition `c` stated once**: in a helper whose arms' domains and values differ in
two projections, a function of the locals it reads, named for `label`'s exit at `k`; else `c`. -/
def test (pfx : String) (label : Label) (k : Nat) (c : Bound) (d₁ d₂ : Domain α)
    (v₁ v₂ : Option Bound) : WM α Bound := do
  let st ← get
  let tests := (d₁.conds.zip d₂.conds).countP (fun ((_, a), (_, b)) => a != b) +
    (match v₁, v₂ with | some a, some b => if a.expr != b.expr then 1 else 0 | _, _ => 0)
  if atomic c.expr || tests < 2 || !(st.helper || !st.frames.isEmpty) then return c
  let add (acc : Option (Array (String × Srt) × Std.HashSet String)) (y : String) (ty : Option Srt) := do
    let (xs, seen) ← acc
    let ty ← ty
    pure (if seen.contains y then (xs, seen) else (xs.push (y, ty), seen.insert y))
  let some (ins, _) := foldLocals add (some (#[], {})) c.expr | return c
  let f := s!"{pfx}${labelName label.name}${k}$test"
  (modify (·.push { name := f, inputs := ins.toList.map fun (y, ty) => (ident y, ty), output := .bool
                    body := c.expr }) : FM Unit)
  return { expr := applySorted f (ins.toList.map (·.2)) .bool (ins.toList.map fun (y, ty) => var { name := y, ty }) }

/-- A block's reading: entered with its inputs, what it needs and its value. -/
abbrev Reader (α : Type) := Array Bound → WM α (Domain α × Option Bound)

/-- **The reader of the block at `t`**, each block's reader `rs` given the readers of the blocks
before it: the knot of a graph whose edges go to earlier blocks, tied by recursion on the
position.  A position of no block reads as `none`. -/
def tie {β : Type} (rs : Array ((Nat → β) → β)) (none : β) (t : Nat) : β :=
  match rs[t]? with
  | some f => f fun t' => if t' < t then tie rs none t' else none
  | Option.none => none
termination_by t

mutual

/-- **The region `r` read**, entered with `args` for its entry's scope, on the path `path`: what
it needs and its value, its blocks' readers made once each in dependency order (`Graph.readers`). -/
def readRegion (R : RdCtx env α) (pfx : String) {s : Srt} {I : Iface} :
    Region env s I → Array Bound → Path → FM (Domain α × Option Bound)
  | .mk graph label entry, args, path => do
    let rs := Graph.readers R pfx graph
    StateT.run' (s := ({ vals := args.reverse, slots := I.scope.reverse.toArray, path
                         counts := (entry.counts (.replicate args.size 0) {}).2 } : WState α)) do
      let (d, v) ← walk R pfx (tie rs.toArray fun _ => fail (.internal "an edge to no block"))
        label 0 entry .top
      -- A helper a surviving call reaches gives its sites once; a helper calls only earlier ones.
      let hs := (← get).helpers.toList.mergeSort (·.1 ≥ ·.1)
      let live := hs.foldl (init := (∅ : Std.HashSet Nat).insertMany d.calls) fun live (t, h) =>
        if live.contains t then live.insertMany h.called else live
      let sites := hs.reverse.foldl (init := d.sites) fun acc (t, h) =>
        if live.contains t then acc ++ h.sites else acc
      return ({ d with sites, calls := #[] }, v)

/-- **Each block's reader**, by its position, given how to read the blocks before it: a helper
over its scope, made once at its first call; at each, its domain less what the path decides. -/
def Graph.readers (R : RdCtx env α) (pfx : String) {s : Srt} :
    {G : Array Iface} → Graph env s G → Vector ((Nat → Reader α) → Reader α) G.size
  | _, .nil => #v[]
  | _, .snoc rest l I body =>
    let rs := Graph.readers R pfx rest
    let t := rs.size
    Vector.cast (by simp) <| rs.push fun dispatch args => do
      let h ← match (← get).helpers[t]? with
        | some h => pure h
        | none => do
          let ps := paramsOf R.nameOf I.scope
          let saved ← modifyGet fun st => (({ st with helpers := {} } : WState α),
            ({ helpers := st.helpers, vals := ps.vars.reverse.toArray.map ({ expr := · })
               slots := I.scope.reverse.toArray, counts := (body.counts (.replicate I.scope.length 0) {}).2
               helper := true } : WState α))
          let (dr, vr) ← walk R pfx dispatch l 0 body .top
          let h ← helperOf pfx s (labelName l.name) ps dr vr
          modify fun st => { saved with helpers := st.helpers.insert t h }
          pure h
      let (d, v) ← Helper.at { h with sites := #[], called := #[] } (args.map (·.expr))
      return ({ d.deciding (Path.decided R (← get).path) with calls := #[t] }, v)

/-- **A block's body from its `k`th instruction on**, after the instructions before it needed
`d`, its edges read by `dispatch`. -/
def walk (R : RdCtx env α) (pfx : String) {s : Srt} (dispatch : Nat → Reader α) (label : Label)
    (k : Nat) {G : Array Iface} {Γ : Scope} : Body env G s Γ → Domain α → WM α (Domain α × Option Bound)
  | .bind v t rhs rest, d => do
    let step (d : Domain α) : WM α (Domain α × Option Bound) := do
      let (d, value) ← readRhs R pfx label k t rhs d
      modify (·.bindAll #[value] #[{ src := .value v, sort := t }])
      walk R pfx dispatch label (k + 1) rest d
    -- The first read of a value to cut at cuts the tree, named after `$`, bare in no label.
    if (← get).cutsAt rhs.idxs then
      let (dh, vh) ← cut R pfx s s!"{labelName label.name}${k}" (step .top)
      return (d.and dh, vh)
    step d
  | .skip rest, d => walk R pfx dispatch label (k + 1) rest d
  | .exit x, d => do
    let st ← get
    let cuts := !st.pending.isEmpty && match x with
      | .branch .. => true
      | .jump (.ret v) => st.cutsAt [v.idx]
      | .jump (.go e) => st.cutsAt (e.args.idxs ++ e.caps.idxs)
      | .jump (.nest _ _ args _) => st.cutsAt args.idxs
      | .unreachable => false
    let step : WM α (Domain α × Option Bound) := match x with
      | .jump a => readArm R pfx dispatch a
      | .branch c t f => do
        let cond ← look R c.idx
        let (n, nt, na) ← (fun st => (st.vals.size, st.path.tested.size, st.path.assumed.size)) <$> get
        modify fun st => { st with path := st.path.testing cond.expr true }
        let (d₁, v₁) ← readArm R pfx dispatch t
        modify fun st => let st := st.cutBack n nt na; { st with path := st.path.testing cond.expr false }
        let (d₂, v₂) ← readArm R pfx dispatch f
        modify (·.cutBack n nt na)
        let cond ← test pfx label k cond d₁ d₂ v₁ v₂
        pure (Domain.ite cond.expr d₁ d₂, Bound.branch cond v₁ v₂)
      | .unreachable => pure (.need .fault (boolLit false), none)
    -- A branch with values to cut at cuts before it, so that each is passed once.
    let (dt, v) ← if cuts then cut R pfx s s!"{labelName label.name}${k}" step else step
    return (d.and dt, v)

/-- **An arm read**: a return's value; an edge, by its block's reader; or the block written here. -/
def readArm (R : RdCtx env α) (pfx : String) {s : Srt} (dispatch : Nat → Reader α) {G : Array Iface}
    {Γ : Scope} : Arm env G s Γ → WM α (Domain α × Option Bound)
  | .ret v => return (.top, some (← look R v.idx))
  | .go e => do dispatch e.target.val (← (e.args.idxs ++ e.caps.idxs).toArray.mapM (look R))
  | .nest l formals args body => do
    let actuals ← args.idxs.toArray.mapM (look R)
    modify (·.bindAll actuals formals.toArray)
    walk R pfx dispatch l 0 body .top

/-- **An instruction at `k` of the block `label` read**, of the sort `t`, after the block's earlier
instructions needed `d`: what the block needs then and the instruction's value, the path past it. -/
def readRhs (R : RdCtx env α) (pfx : String) (label : Label) (k : Nat) {Γ : Scope} (t : Srt) :
    Rhs env Γ → Domain α → WM α (Domain α × Bound)
  | rhs, d => do
    let unitB : Bound := { expr := R.unit }
    let vs ← rhs.idxs.foldlM (fun (m : Std.HashMap Nat Bound) i => return m.insert i (← look R i)) {}
    let val (i : Nat) : FM Expr := return (← found "an instruction's operand" vs[i]?).expr
    let path := (← get).path
    let need (d : Domain α) (kind : Core.AssertKind) (c : Expr) : Domain α :=
      d.needing (Path.decided R path kind c) kind c
    match rhs with
    | .lit c => pure (d, { expr := ← located label k (litExpr (env := env) c) })
    | .read _ x => pure (d, ← found "an instruction's operand" vs[x.val]?)
    | .check _ kind c => pure (need d kind (← val c.idx), unitB)
    | .assume _ (.restated _) c | .guard _ (.restated _) c =>
      let e ← val c.idx
      unless path.assumed.contains e && !path.tested.contains (e, true) do
        modify fun st => { st with path := st.path.testing e true }
      -- The check before it establishes a downcast's class, not what the class does not.
      let d := if rhs matches .guard _ (.restated .downcast) _ then
        d.withSite (.receipt .downcast, R.info label k) else d
      pure (d, unitB)
    -- A guard is a part of where the region is defined, known past it; a downcast's site a receipt.
    | .assume _ .downcast c | .guard _ .downcast c =>
      let e ← val c.idx
      let (d, role) : Domain α × Role := if rhs matches .guard .. then
        (need d .fault e, .receipt .downcast) else (d, .assumes .downcast)
      modify fun st => { st with path := { st.path with assumed := st.path.assumed.push e } }
      pure (d.withSite (role, R.info label k), unitB)
    | .assume _ .fact c | .guard _ .fact c => pure (need d .fault (← val c.idx), unitB)
    | .op name o site =>
      match o.emit t (← Sig.Args.mapM (fun i => val i.val) site) with
      | .value e => pure (d, { expr := e })
      | .unit => pure (d, unitB)
      | .guarded g e =>
        pure (d.and (if path.decides g then .top else need .top .fault g.holds), { expr := e })
      | .applied domain e =>
        if R.inBinder then located label k (fail .callInBinder)
        -- One domain, each kind's part the definition's unless the path decides it.
        let part (k : Core.AssertKind) : Expr := match domain.lookup k with
          | some c => if Path.decided R path k c then boolLit true else c
          | none => boolLit true
        pure (d.and { conds := Core.AssertKind.all.map fun k => (k, part k) }, { expr := e })
      | _ => located label k (fail (.notExpression name))
    | .quant _ free index sort _ body actuals triggers =>
      if R.checked && free then located label k (fail .freeInChecked)
      let name := R.nameOf index
      let xb : Bound := { expr := var { name, ty := sort } }
      let captured ← actuals.idxs.toArray.mapM fun i => found "a binder's capture" vs[i]?
      if captured.any (reads name ·.expr) then
        located label k (fail (.internal "a binder's index is read by what it captures"))
      let (needs, ret) ← readRegion { R with inBinder := true } pfx body (#[xb] ++ captured) {}
      -- A free binder holds where its fault parts do; an unmodelled part is refused anywhere.
      if free && !needs.total .unmodelled then located label k (fail .freeUnmodelled)
      let ts ← triggerValues R pfx name sort triggers fun i => found "a trigger's capture" vs[i]?
      let (bn, bv) := quantify free name sort needs ret ts
      pure (d.and bn, bv)

/-- The values of a binder's triggers, each read in its own region entered at the binder's index
`index` of the sort `sort` (its body's formal, which the binder closes), the binder's scope read
by `val`: a trigger's own formal is another value, never bound. -/
def triggerValues (R : RdCtx env α) (pfx : String) (index : String) (sort : Srt) {Γ : Scope} :
    Triggers env sort Γ → (Nat → FM Bound) → FM (List Expr)
  | .nil, _ => pure []
  | .cons _ _ _ r actuals rest, val => do
    let xb : Bound := { expr := var { name := index, ty := sort } }
    let captured ← actuals.idxs.toArray.mapM val
    if captured.any (reads index ·.expr) then
      fail (.internal "a binder's index is read by what its trigger captures")
    let ins := #[xb] ++ captured
    let (_, v) ← readRegion { R with inBinder := false } pfx r ins {}
    let some v := v | fail .regionShape
    return v.expr :: (← triggerValues R pfx index sort rest val)

end

end

end Strata.Dyn.Pivot
