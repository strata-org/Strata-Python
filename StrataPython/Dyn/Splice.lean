/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.IR
public import Std.Data.HashMap
public import Std.Data.HashSet
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Copying a function's body into a call site

`spliceBody` replaces calls in a body by copies of the callees' bodies, and `unspliceFunc` takes a
function back. Neither knows what a call is in the source language: the caller gives, for
each call to replace, the copy of the callee to put in its place, made by `copyBody`, and the
instructions to drop.

A copy is the callee's top-level blocks with every label given a new root segment and its counter
moved by an offset, and every value id moved by an offset, except for the values that the caller
maps to values of the call site (`Fold`). The caller gives each copy its own range of label
counters, so that the copies' labels don't share counters: the checker's map of labels
(`LabelMap`) keeps the labels with one counter in one list.
Each of the callee's own returns, `ret(%x)` with `%x` made in the same block by `base.ok` or
`base.error`, becomes a jump: `ok v` to the continuation block, which takes the call's result as its
one parameter and holds the instructions that followed the call; `error e` to the call's error
target, with `e` after the target's bound arguments. The returns of regions nested in the callee are
copied unchanged: they still leave their own region. The block that held the call keeps its label
and the instructions before the call, and jumps to the copy's entry; the copy and the continuation
follow it in its body. Blocks that a body's entry no longer reaches are pruned.

`unspliceFunc` inverts each step from the result and each copy's `CopyRecord` of what was removed,
without the pass's code, so that a caller can compare its result with the input. Every value that a copy uses is
one of its own, a value the fold mapped it to, or a bound argument of the error target, and nothing
outside the copy uses one of its values; every transfer out of a copy is a rewritten return.
-/

namespace StrataPython.Dyn.Splice

open Strata.Dyn

public section

variable {env : Env Unit} {α : Type}

/-! ## Renaming a callee's body -/

/-- How a callee's labels and values are named in its copy: each label `p.i` becomes
`root.p.(i + step + 1)`, any other label `l` becomes `root.l`, and the continuation is
`root.return.step`; each value id `v` becomes `v + offset`, except those that `subst` maps to a
value of the call site. -/
structure Renaming where
  root : String
  offset : Nat
  step : Nat := 0
  subst : Std.HashMap ValId ValId := {}

/-- `n` with `root` as its new first segment. -/
def Name.under (root : String) : Name → Name
  | .base => .str .base root
  | .str p s => .str (Name.under root p) s
  | .num p i => .num (Name.under root p) i

/-- `n` without its first segment `root`, if it has it. -/
def Name.outOf (root : String) : Name → Option Name
  | .base => none
  | .str .base s => if s == root then some .base else none
  | .str p s => (Name.outOf root p).map (.str · s)
  | .num p i => (Name.outOf root p).map (.num · i)

/-- The first segment of `n`, if it is a string. -/
def Name.first? : Name → Option String
  | .base => none
  | .str .base s => some s
  | .num .base _ => none
  | .str p _ => Name.first? p
  | .num p _ => Name.first? p

def Renaming.val (r : Renaming) (v : ValId) : ValId :=
  match r.subst[v]? with
  | some w => w
  | none => ⟨v.id + r.offset⟩

/-- A label of the callee in its copy. `Label.exit` is no block's label, and stays. -/
def Renaming.label (r : Renaming) (l : Label) : Label :=
  if l == Label.exit then l else
  match l.name with
  | .num p i => ⟨.num (Name.under r.root p) (i + r.step + 1)⟩
  | n => ⟨Name.under r.root n⟩

/-- The copy's continuation block, which no label of the callee is renamed to. -/
def Renaming.cont (r : Renaming) : Label := ⟨.num (.str (.str .base r.root) "return") r.step⟩

def Renaming.target (r : Renaming) (k : Target.Raw) : Target.Raw :=
  ⟨r.label k.label, k.args.map r.val⟩

def Renaming.decl (r : Renaming) (d : ValDecl env) : ValDecl env :=
  { d with id := r.val d.id }

mutual

def renameInstr (r : Renaming) : Instruction env α → Instruction env α
  | .const info d c => .const info (r.decl d) c
  | .apply info d op ta args succs ⟨regions⟩ =>
    .apply info (r.decl d) op ta (args.map r.val) (succs.map r.target)
      ⟨renameRegions r regions []⟩

def renameTerm (r : Renaming) : Terminator env α → Terminator env α
  | .apply info op ta args succs ⟨regions⟩ =>
    .apply info op ta (args.map r.val) (succs.map r.target) ⟨renameRegions r regions []⟩

def renameInstrs (r : Renaming) :
    List (Instruction env α) → List (Instruction env α) → List (Instruction env α)
  | [], acc => acc.reverse
  | i :: is, acc => renameInstrs r is (renameInstr r i :: acc)

def renameBlock (r : Renaming) : Block env α → Block env α
  | ⟨l, ps, ⟨is⟩, t, info⟩ =>
    ⟨r.label l, ps.map r.decl, ⟨renameInstrs r is []⟩, renameTerm r t, info⟩

def renameBlocks (r : Renaming) : List (Block env α) → List (Block env α) → List (Block env α)
  | [], acc => acc.reverse
  | b :: bs, acc => renameBlocks r bs (renameBlock r b :: acc)

def renameRegions (r : Renaming) :
    List (Region env α) → List (Region env α) → List (Region env α)
  | [], acc => acc.reverse
  | ⟨⟨bs⟩⟩ :: rs, acc => renameRegions r rs (⟨⟨renameBlocks r bs []⟩⟩ :: acc)

end

/-! ## The copy -/

/-- What the caller removes from the callee's entry block before it is copied: the entry's
parameters, and the instructions at `drop` (positions in the entry block), whose results the
renaming maps to values of the call site. -/
structure Fold (env : Env Unit) (α : Type) where
  params : Array (ValDecl env)
  drop : Array (Nat × Instruction env α)

/-- A removed return of a copied block: the block's label in the callee, the position of its
`base.ok` or `base.error` instruction, and that instruction. -/
structure RemovedExit (env : Env Unit) (α : Type) where
  label : Label
  pos : Nat
  instr : Instruction env α

/-- A copy of a callee for one call, ready to put in place of the call. -/
structure Copy (env : Env Unit) (α : Type) where
  /-- The call's result. -/
  call : ValDecl env
  /-- The call's annotation, which the jump into the copy and the continuation block take. -/
  info : α
  entry : Label
  cont : Label
  blocks : Array (Block env α)

private def okName [base ≼ env] : Name := (Base.Except.ok.ref (e := env)).name
private def errorName [base ≼ env] : Name := (Base.Except.error.ref (e := env)).name
private def jumpName [base ≼ env] : Name := (Base.jump.ref (e := env)).name

/-- The block `b` of a callee with its own return made a jump: `ok v` to `cont` with `v`, `error e`
to `err` with `e` after its bound arguments; and the removed instruction. A block that leaves its
body in another way is refused. -/
def rewriteExit [base ≼ env] (cont : Label) (err : Target.Raw) (b : Block env α) :
    Except String (Block env α × Option (Nat × Instruction env α)) := do
  if b.instrs.any fun i => i.succs.any (·.label == Label.exit) then
    throw "an instruction of the callee leaves its body"
  match b.term with
  | .apply info op _ args succs regions =>
    unless succs.any (·.label == Label.exit) do return (b, none)
    unless op.name == jumpName (env := env) && args.isEmpty && regions.isEmpty && succs.size == 1 do
      throw "the callee leaves its body other than by a return"
    let some (k0 : Target.Raw) := succs[0]? | throw "a return of the callee without its value"
    let some x := k0.args[0]? | throw "a return of the callee without its value"
    unless k0.args.size == 1 do throw "a return of the callee with more than one value"
    let some k := b.instrs.findIdx? (·.result.id == x)
      | throw "a return of the callee of a value that its block doesn't make"
    match b.instrs[k]? with
    | some i@(.apply _ _ op' _ #[v] #[] #[]) =>
      let instrs := b.instrs.eraseIdxIfInBounds k
      if op'.name == okName (env := env) then
        return ({ b with instrs, term := .jump info ⟨cont, #[v]⟩ }, some (k, i))
      else if op'.name == errorName (env := env) then
        return ({ b with instrs, term := .jump info ⟨err.label, err.args.push v⟩ }, some (k, i))
      else throw "a return of the callee of a value that base.ok or base.error doesn't make"
    | _ => throw "a return of the callee of a value that base.ok or base.error doesn't make"

/-- The copy of a callee's top-level blocks `body` for the call `call ^err` at `info`: the fold
removed, the blocks renamed by `r`, then each own return made a jump to the continuation or to `err`;
with the removed returns, as they are in the copy. -/
def copyBody [base ≼ env] (r : Renaming) (fold : Fold env α) (call : ValDecl env) (info : α)
    (err : Target.Raw) (body : Array (Block env α)) :
    Except String (Copy env α × Array (RemovedExit env α)) := do
  let some entry := body[0]? | throw "the callee has no blocks"
  let dropAt : Std.HashSet Nat := fold.drop.foldl (·.insert ·.1) {}
  let entry := { entry with
    params := #[]
    instrs := entry.instrs.zipIdx.filterMap fun (i, k) => if dropAt.contains k then none else some i }
  let body := (body.set! 0 entry).map (renameBlock r)
  let cont := r.cont
  let mut blocks : Array (Block env α) := #[]
  let mut removed : Array (RemovedExit env α) := #[]
  for b in body do
    let (b', ex) ← rewriteExit cont err b
    if let some (k, i) := ex then removed := removed.push ⟨b.label, k, i⟩
    blocks := blocks.push b'
  return ({ call, info, entry := r.label entry.label, cont, blocks }, removed)

/-! ## Putting copies in place -/

/-- A dropped instruction of a body: its block, its position there, and the instruction. -/
structure Dropped (env : Env Unit) (α : Type) where
  label : Label
  pos : Nat
  instr : Instruction env α

/-- The body `bs` with each call whose result `copies` maps replaced by its copy, and each
instruction whose result is in `drop` removed; with the dropped instructions. -/
def spliceBody [base ≼ env] (copies : Std.HashMap ValId (Copy env α)) (drop : Std.HashSet ValId)
    (bs : Array (Block env α)) : Array (Block env α) × Array (Dropped env α) := Id.run do
  let mut out : Array (Block env α) := #[]
  let mut dropped : Array (Dropped env α) := #[]
  for b in bs do
    let mut cur : Block env α := { b with instrs := #[] }
    for (i, k) in b.instrs.zipIdx do
      let id := i.result.id
      if drop.contains id then
        dropped := dropped.push ⟨b.label, k, i⟩
      else match copies[id]? with
        | some c =>
          out := out.push { cur with term := .jump c.info ⟨c.entry, #[]⟩ }
          out := out ++ c.blocks
          cur := { label := c.cont, params := #[c.call], instrs := #[], term := b.term, info := c.info }
        | none => cur := { cur with instrs := cur.instrs.push i }
    out := out.push { cur with term := b.term }
  return (out, dropped)

/-- The labels that a block may transfer to. -/
def Block.targets (b : Block env α) : Array Label :=
  (b.instrs.flatMap (·.succs) ++ b.term.succs).map (·.label)

/-- The body `bs` without the blocks that its entry doesn't reach, and those blocks, each with its
position in `bs`. -/
def prune (bs : Array (Block env α)) : Array (Block env α) × Array (Nat × Block env α) := Id.run do
  let index : Std.HashMap Label Nat := bs.zipIdx.foldl (init := {}) fun m (b, i) => m.insert b.label i
  -- A block is marked when it is first pushed, so it is popped at most once.
  let mut seen : Std.HashSet Nat := if bs.isEmpty then {} else ({} : Std.HashSet Nat).insert 0
  let mut todo : Array Nat := if bs.isEmpty then #[] else #[0]
  for _ in [0:bs.size] do
    let some i := todo.back? | break
    todo := todo.pop
    let some b := bs[i]? | continue
    for l in Block.targets b do
      if let some j := index[l]? then
        unless seen.contains j do
          seen := seen.insert j
          todo := todo.push j
  let mut kept : Array (Block env α) := #[]
  let mut gone : Array (Nat × Block env α) := #[]
  for (b, i) in bs.zipIdx do
    if seen.contains i then kept := kept.push b else gone := gone.push (i, b)
  return (kept, gone)

/-! ## Every body of a function -/

mutual

/-- `f` on every body nested in the instruction, inner ones first, threading `st` in the monad
`m`. -/
def Instruction.mapBodiesM {m : Type → Type} [Monad m] {σ : Type}
    (f : σ → Array (Block env α) → m (Array (Block env α) × σ))
    (st : σ) : Instruction env α → m (Instruction env α × σ)
  | .const info d c => pure (.const info d c, st)
  | .apply info d r ta args succs ⟨regions⟩ => do
    let (rs, st) ← Region.mapBodiesListM f st regions []
    pure (.apply info d r ta args succs ⟨rs⟩, st)

def Terminator.mapBodiesM {m : Type → Type} [Monad m] {σ : Type}
    (f : σ → Array (Block env α) → m (Array (Block env α) × σ))
    (st : σ) : Terminator env α → m (Terminator env α × σ)
  | .apply info r ta args succs ⟨regions⟩ => do
    let (rs, st) ← Region.mapBodiesListM f st regions []
    pure (.apply info r ta args succs ⟨rs⟩, st)

def Instruction.mapBodiesListM {m : Type → Type} [Monad m] {σ : Type}
    (f : σ → Array (Block env α) → m (Array (Block env α) × σ)) (st : σ) :
    List (Instruction env α) → List (Instruction env α) → m (List (Instruction env α) × σ)
  | [], acc => pure (acc.reverse, st)
  | i :: is, acc => do
    let (i, st) ← Instruction.mapBodiesM f st i
    Instruction.mapBodiesListM f st is (i :: acc)

def Block.mapBodiesListM {m : Type → Type} [Monad m] {σ : Type}
    (f : σ → Array (Block env α) → m (Array (Block env α) × σ)) (st : σ) :
    List (Block env α) → List (Block env α) → m (List (Block env α) × σ)
  | [], acc => pure (acc.reverse, st)
  | ⟨l, ps, ⟨is⟩, t, info⟩ :: bs, acc => do
    let (is, st) ← Instruction.mapBodiesListM f st is []
    let (t, st) ← Terminator.mapBodiesM f st t
    Block.mapBodiesListM f st bs (⟨l, ps, ⟨is⟩, t, info⟩ :: acc)

def Region.mapBodiesListM {m : Type → Type} [Monad m] {σ : Type}
    (f : σ → Array (Block env α) → m (Array (Block env α) × σ)) (st : σ) :
    List (Region env α) → List (Region env α) → m (List (Region env α) × σ)
  | [], acc => pure (acc.reverse, st)
  | ⟨⟨bs⟩⟩ :: rs, acc => do
    let (bs, st) ← Block.mapBodiesListM f st bs []
    let (bs, st) ← f st bs.toArray
    Region.mapBodiesListM f st rs (⟨bs⟩ :: acc)

end

/-- `f` on every body of the function's own blocks, inner ones first, then on the top-level body;
its contract stays as it is. -/
def Func.mapBodies {σ : Type} (f : σ → Array (Block env α) → Array (Block env α) × σ) (st : σ)
    (fn : Func env α) : Func env α × σ :=
  Id.run do
    let (bs, st) ← Block.mapBodiesListM (m := Id) (fun st bs => pure (f st bs)) st fn.blocks.toList []
    let (bs, st) := f st bs.toArray
    return ({ fn with blocks := bs }, st)

/-! ## Taking copies back -/

/-- What `unspliceFunc` needs to take one copy back: the renaming `rename`, the number of the callee's value
names, the removed call, the copy's entry and continuation, the fold, the removed returns (as they
were in the copy, by the copy's labels), the callee's pruned blocks (with their positions in the
callee's body), and the call site's dropped instructions and pruned blocks (with their positions in
the call site's body), and the continuation if it was pruned. -/
structure CopyRecord (env : Env Unit) (α : Type) where
  rename : Renaming
  names : Nat
  call : Instruction env α
  entry : Label
  cont : Label
  fold : Fold env α
  exits : Array (RemovedExit env α)
  pruned : Array (Nat × Block env α)
  dropped : Array (Dropped env α)
  prunedHost : Array (Nat × Block env α)
  /-- The continuation, if pruned: when no return of the callee is `ok`, nothing reaches it. -/
  prunedCont : Option (Block env α) := none

/-- The call's error target, the one successor of a raising call. -/
def CopyRecord.err (c : CopyRecord env α) : Option Target.Raw := c.call.succs[0]?

/-- The callee's value for the copy's value `v`. -/
def CopyRecord.unval (c : CopyRecord env α) (inv : Std.HashMap ValId ValId) (v : ValId) :
    Except String ValId :=
  if c.rename.offset ≤ v.id && v.id < c.rename.offset + c.names then
    pure ⟨v.id - c.rename.offset⟩
  else match inv[v]? with
    | some w => pure w
    | none => throw s!"a copy of {c.rename.root} uses a value that is not its own"

/-- The callee's label for the copy's label `l`; `Label.exit` stays. -/
def CopyRecord.unlabel (c : CopyRecord env α) (l : Label) : Except String Label :=
  let out := fun (_ : Unit) => throw s!"a copy of {c.rename.root} transfers out of the copy"
  if l == Label.exit then pure l
  else match l.name with
    | .num p i => match Name.outOf c.rename.root p with
      | some n => if c.rename.step < i then pure ⟨.num n (i - c.rename.step - 1)⟩ else out ()
      | none => out ()
    | n => match Name.outOf c.rename.root n with
      | some n => pure ⟨n⟩
      | none => out ()

/-- Whether `l` is the label of a block of the copy: the renaming of a label of the callee. -/
def CopyRecord.isCopy (c : CopyRecord env α) (l : Label) : Bool :=
  l != Label.exit && (c.unlabel l).toOption.isSome

mutual

def unInstr (c : CopyRecord env α) (inv : Std.HashMap ValId ValId) :
    Instruction env α → Except String (Instruction env α)
  | .const info d c' => do return .const info { d with id := ← c.unval {} d.id } c'
  | .apply info d op ta args succs ⟨regions⟩ => do
    let d := { d with id := ← c.unval {} d.id }
    let args ← args.mapM (c.unval inv)
    let succs ← succs.mapM fun k => do
      return ⟨← c.unlabel k.label, ← k.args.mapM (c.unval inv)⟩
    return .apply info d op ta args succs ⟨← unRegions c inv regions []⟩

def unTerm (c : CopyRecord env α) (inv : Std.HashMap ValId ValId) :
    Terminator env α → Except String (Terminator env α)
  | .apply info op ta args succs ⟨regions⟩ => do
    let args ← args.mapM (c.unval inv)
    let succs ← succs.mapM fun k => do
      return ⟨← c.unlabel k.label, ← k.args.mapM (c.unval inv)⟩
    return .apply info op ta args succs ⟨← unRegions c inv regions []⟩

def unInstrs (c : CopyRecord env α) (inv : Std.HashMap ValId ValId) :
    List (Instruction env α) → List (Instruction env α) → Except String (List (Instruction env α))
  | [], acc => pure acc.reverse
  | i :: is, acc => do unInstrs c inv is ((← unInstr c inv i) :: acc)

def unBlock (c : CopyRecord env α) (inv : Std.HashMap ValId ValId) :
    Block env α → Except String (Block env α)
  | ⟨l, ps, ⟨is⟩, t, info⟩ => do
    let l ← c.unlabel l
    let ps ← ps.mapM fun d => do return { d with id := ← c.unval {} d.id }
    return ⟨l, ps, ⟨← unInstrs c inv is []⟩, ← unTerm c inv t, info⟩

def unBlocks (c : CopyRecord env α) (inv : Std.HashMap ValId ValId) :
    List (Block env α) → List (Block env α) → Except String (List (Block env α))
  | [], acc => pure acc.reverse
  | b :: bs, acc => do unBlocks c inv bs ((← unBlock c inv b) :: acc)

def unRegions (c : CopyRecord env α) (inv : Std.HashMap ValId ValId) :
    List (Region env α) → List (Region env α) → Except String (List (Region env α))
  | [], acc => pure acc.reverse
  | ⟨⟨bs⟩⟩ :: rs, acc => do unRegions c inv rs (⟨⟨← unBlocks c inv bs []⟩⟩ :: acc)

end

/-- `xs` with each `(k, x)` of `ins` put at position `k` of the result, in one pass; the positions
must be distinct. -/
def insertAll {β : Type} (xs : Array β) (ins : Array (Nat × β)) : Except String (Array β) := do
  let ins := ins.qsort (·.1 < ·.1)
  let mut out : Array β := Array.mkEmpty (xs.size + ins.size)
  let mut j := 0
  for (k, x) in ins do
    unless out.size ≤ k do throw "two recorded instructions at one position"
    let n := k - out.size
    unless j + n ≤ xs.size do throw "a recorded position past the end"
    out := out ++ xs.extract j (j + n)
    j := j + n
    out := out.push x
  return out ++ xs.extract j xs.size

/-- The copy's top-level block `b` with its rewritten return put back as `ret`, from the jump's own
arguments: the record gives only the removed instruction's result, type arguments and annotation. -/
private def unExit [base ≼ env] (c : CopyRecord env α) (exits : Std.HashMap Label (RemovedExit env α))
    (b : Block env α) : Except String (Block env α × Bool) := do
  let isCopy := c.isCopy
  if b.instrs.any fun i => i.succs.any fun k => k.label == Label.exit || !isCopy k.label then
    throw s!"an instruction of the copy of {c.rename.root} transfers out of the copy"
  let some err := c.err | throw "the recorded call has no error target"
  match b.term with
  | .apply info op ta args succs regions =>
    if succs.any (·.label == Label.exit) then
      throw s!"a block of the copy of {c.rename.root} returns"
    unless succs.any fun k => !isCopy k.label do return (b, false)
    let some ex := exits[b.label]?
      | throw s!"a block of the copy of {c.rename.root} leaves it with no recorded return"
    unless op.name == jumpName (env := env) && args.isEmpty && regions.isEmpty &&
        succs.size == 1 && ta.args.isEmpty do
      throw s!"the copy of {c.rename.root} leaves other than by a jump"
    let some k := succs[0]? | throw "no successor"
    match ex.instr with
    | .apply i d op' ta' #[v] #[] #[] =>
      let ok := op'.name == okName (env := env)
      let error := op'.name == errorName (env := env)
      let some a := k.args.back? | throw "a jump out of the copy with no value"
      unless v == a do throw s!"a jump out of the copy of {c.rename.root} passes another value"
      if ok then
        unless k.label == c.cont && k.args.size == 1 do
          throw s!"an ok return of the copy of {c.rename.root} jumps elsewhere than its continuation"
      else if error then
        unless k.label == err.label && k.args == err.args.push a do
          throw s!"an error return of the copy of {c.rename.root} jumps elsewhere than the call's \
            error target"
      else throw "a recorded return that base.ok or base.error doesn't make"
      let instr : Instruction env α := .apply i d op' ta' #[a] #[] #[]
      unless ex.pos ≤ b.instrs.size do throw "a recorded position past the end"
      let instrs := b.instrs.insertIdx! ex.pos instr
      return ({ b with instrs, term := .ret info d.id }, true)
    | _ => throw "a recorded return that base.ok or base.error doesn't make"

/-- The callee's top-level blocks, rebuilt from its copy `cbs`. -/
def rebuildCallee [base ≼ env] (c : CopyRecord env α) (cbs : Array (Block env α)) :
    Except String (Array (Block env α)) := do
  let exits : Std.HashMap Label (RemovedExit env α) :=
    c.exits.foldl (init := {}) fun m e => m.insert e.label e
  let inv : Std.HashMap ValId ValId := c.rename.subst.fold (init := {}) fun m k v => m.insert v k
  unless inv.size == c.rename.subst.size do
    throw s!"the renaming of {c.rename.root} maps two values of the callee to one"
  let mut used := 0
  let mut out : Array (Block env α) := #[]
  for b in cbs do
    let (b, ex) ← unExit c exits b
    if ex then used := used + 1
    out := out.push (← unBlock c inv b)
  unless used == c.exits.size do throw s!"a recorded return of {c.rename.root} has no block"
  let some e := out[0]? | throw s!"the copy of {c.rename.root} has no blocks"
  let instrs ← insertAll e.instrs c.fold.drop
  insertAll (out.set! 0 { e with params := c.fold.params, instrs }) c.pruned

/-- The state of `unspliceFunc`: each rebuilt callee by its root, and the copies taken back. -/
structure Undone (env : Env Unit) (α : Type) where
  callees : Array (String × Array (Block env α)) := #[]

/-- A body with every copy of `records` (by entry label) in it taken back, and the call site's
dropped instructions and pruned blocks put back. -/
def unspliceBody [base ≼ env] (records : Std.HashMap Label (CopyRecord env α)) (st : Undone env α)
    (bs : Array (Block env α)) : Except String (Array (Block env α) × Undone env α) := do
  let mut st := st
  let mut out : Array (Block env α) := #[]
  let mut here : Array (CopyRecord env α) := #[]
  let mut i := 0
  let mut cur : Option (Block env α) := none
  for _ in [0:bs.size + records.size + 1] do
    let b ← match cur with
      | some b => pure b
      | none => match bs[i]? with
        | some b => i := i + 1; pure b
        | none => break
    cur := none
    let into : Option (CopyRecord env α) := match b.term with
      | .apply _ op ta args #[k] #[] =>
        if op.name == jumpName (env := env) && ta.args.isEmpty && args.isEmpty && k.args.isEmpty then
          records[k.label]?
        else none
      | _ => none
    match into with
    | none => out := out.push b
    | some c =>
      let root := c.rename.root
      let isCopy := c.isCopy
      unless (bs[i]?.map (·.label)) == some c.entry do
        throw s!"the copy of {root} doesn't follow the block that jumps into it"
      let mut cbs : Array (Block env α) := #[]
      for _ in [i:bs.size] do
        match bs[i]? with
        | some b => if isCopy b.label then cbs := cbs.push b; i := i + 1 else break
        | none => break
      let k ← match bs[i]?, c.prunedCont with
        | some k, _ =>
          if k.label == c.cont then i := i + 1; pure k
          else match c.prunedCont with
            | some k => pure k
            | none => throw s!"the copy of {root} has no continuation after it"
        | none, some k => pure k
        | none, none => throw s!"the copy of {root} has no continuation after it"
      unless k.label == c.cont do throw s!"the recorded continuation of {root} isn't its own"
      unless k.params == #[c.call.result] do
        throw s!"the continuation of {root} doesn't take the call's result"
      st := { st with callees := st.callees.push (root, ← rebuildCallee c cbs) }
      here := here.push c
      cur := some { b with instrs := b.instrs.push c.call ++ k.instrs, term := k.term }
  -- The call site's dropped instructions, then its pruned blocks.
  let dropped : Std.HashMap Label (Array (Nat × Instruction env α)) :=
    here.foldl (init := {}) fun m c => c.dropped.foldl (init := m) fun m d =>
      m.alter d.label fun o => some ((o.getD #[]).push (d.pos, d.instr))
  for (b, j) in out.zipIdx do
    if let some ins := dropped[b.label]? then
      out := out.set! j { b with instrs := ← insertAll b.instrs ins }
  return (← insertAll out (here.flatMap (·.prunedHost)), st)

/-- The function with every copy of `records` taken back, at any depth, and the rebuilt callees. -/
def unspliceFunc [base ≼ env] (records : Std.HashMap Label (CopyRecord env α)) (fn : Func env α) :
    Except String (Func env α × Array (String × Array (Block env α))) := do
  let (bs, st) ← Block.mapBodiesListM (unspliceBody records) {} fn.blocks.toList []
  let (bs, st) ← unspliceBody records st bs.toArray
  unless st.callees.size == records.size do throw "a recorded copy isn't in the function"
  return ({ fn with blocks := bs }, st.callees)

end

end StrataPython.Dyn.Splice
