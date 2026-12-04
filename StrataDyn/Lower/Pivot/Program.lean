/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Lower.Pivot.Fold
public import StrataDyn.Lower.Pivot.Match
public import StrataDyn.Lower.Pivot.StateUse
public import StrataDyn.Lower.Plain
public import StrataDyn.Lower.Convert.Definable
public import StrataDyn.Lower.Convert.Procedure
public import StrataDyn.Lower.Convert.TypeDecls

set_option autoImplicit false

/-!
# The module as Core, through the pivot

`Pivot.program` converts a module at the boundary: each function elaborated into the pivot
(`Pivot.Elab`), matched against the module (`Pivot.Match`) and folded into Core: a function with
a definition into a Core function, every other into a procedure of one local per value, but an
idle one (abstract, without a contract, and named by no function), which it leaves out.  The
labels, statements, loop heads and locals declared ahead are the site's maps (`Convert.Names`);
each helper is a Core function declared before every procedure; Core's checker, the gate, follows.

A procedure's body is one command per instruction into its result's local; a pure value used once,
later in its block, with no write of a local it reads between, is read in place (`InPlace`).  The
one theorem, `fnEnv_isUsed`, is exported: which values the environment counts as used; it sits
beside `fnEnv` so that an importer needs no `import all`.
-/

namespace Strata.Dyn.Pivot

@[expose] public section

open Lambda Convert

variable {env : Env Unit} [base ≼ env] [Core.Vocab.env ≼ env] {α : Type}

/-- The annotation at `k` of the block `label`: its instruction's, or past them its terminator's. -/
def infoAt (blocks : Std.HashMap Label (Block env α)) (dflt : α) (label : Label) (k : Nat) : α :=
  match blocks[label]? with
  | some b => if h : k < b.instrs.size then b.instrs[k].info else b.term.info
  | none => dflt

/-- **An instruction's commands** of `f`, its result `res` at the local `x`: its definition's
commands and its local assigned, its statements by role, the local it declares ahead, its rows. -/
def stepCmds (unitValue : Expr) (f : Name) (inEntry : Bool) (x : String) (res : ValDecl env)
    (sort : Srt) (used : Bool) (info : α) (defn : Definition) (sites : Array (Role × α)) :
    Array Convert.Cmd × Option (ValDecl env) × Array (Statement α) :=
  let define (e : Imperative.ExprOrNondet Core.Expression) : Array Convert.Cmd :=
    #[if inEntry then .cmd (.init (ident x) (.forAll [] sort) e md) else setCmd x e]
  let ahead := if inEntry then none else some res
  let procedure := procedureName f
  let statements (stated : Array (Role × Expr)) : Array Convert.Cmd × Array (Statement α) :=
    (stated.map fun (r, e) => r.cmd (r.label f x) e,
      pathRows procedure x .command sites ++ stated.map fun (role, _) =>
        { procedure, label := role.label f x, role, place := .command, origin := info })
  match defn with
  | .value e => (define (.det e), ahead, #[])
  | .stated role cond =>
    let (is, ss) := statements #[(role, cond)]
    if used then (is ++ define (.det unitValue), ahead, ss) else (is, none, ss)
  | .guarded g e =>
    let (is, ss) := statements (if g.others == some [] then #[] else #[(.asserts .fault, g.holds)])
    (is ++ define (.det e), ahead, ss)
  | .applied domain e =>
    let (is, ss) := statements (domain.toArray.map fun (kind, part) => (.asserts kind, part))
    (is ++ define (.det e), ahead, ss)
  | .chosen => (define .nondet, ahead, #[])
  | .unit => if used then (define (.det unitValue), ahead, #[]) else (#[], none, #[])
  | .effect cmd => if used then (#[cmd] ++ define (.det unitValue), ahead, #[]) else (#[cmd], none, #[])
  -- A cell made outside the entry is declared there, ahead, and set where it is made.
  | .init cmd => match cmd, inEntry with
    | .cmd (.init _ _ e _), false => (#[setCmd x e], some res, #[])
    | cmd, _ => (#[cmd], none, #[])
  | .written cmd marked =>
    let (is, ss) := if marked then statements #[(.marks, boolLit true)] else (#[], #[])
    (#[cmd] ++ is, some res, ss)
  | .none => (#[], none, #[])

/-- An item of a loop head: its supplier, result, annotation, expression and sites. -/
structure Item (α : Type) where
  supplier : Core.Supplier
  result : ValId
  info : α
  expr : Expr
  sites : Array (Role × α)

/-- The items of a loop invariant `supplier` states, its region defined on `d`, of value `p`,
after the gaps `gaps`. -/
def headItems (supplier : Core.Supplier) (res : ValId) (info : α) (gaps d p : Expr)
    (gapSites sites : Array (Role × α)) : Array (Item α) :=
  let item (supplier : Core.Supplier) (guard expr : Expr) (sites : Array (Role × α)) : Item α :=
    { supplier, result := res, info, expr := implies guard expr, sites }
  match supplier with
  | .source => #[item .source (boolLit true) (conj d p) sites]
  | .gap =>
    (if d != boolLit true then #[item .lowering gaps d (gapSites ++ sites)] else #[]).push
      (item .gap gaps (implies d p) (gapSites ++ sites))
  | supplier => #[item supplier gaps (conj d p) (gapSites ++ sites)]

/-- What converting a function reads beyond its elaboration: the metadata and supplier of an annotation. -/
structure Out (α : Type) where
  origin : α → Imperative.MetaData Core.Expression
  supplier : α → Core.Supplier

/-! ## Reading in place: the operand map -/

/-- The value a command assigns its local, if it is one `init` or `set` of a value. -/
def assigned : Array Convert.Cmd → Option Expr
  | #[.cmd (.init _ _ (.det e) _)] | #[.cmd (.set _ (.det e) _)] => some e
  | _ => none

/-- `f` folded over each expression the command reads: a value, a condition, a call's inputs. -/
def Cmd.foldReads {β : Type} (f : β → Expr → β) (acc : β) : Convert.Cmd → β
  | .cmd (.init _ _ (.det e) _) | .cmd (.set _ (.det e) _) | .cmd (.assert _ e _)
  | .cmd (.assume _ e _) | .cmd (.cover _ e _) => f acc e
  | .call _ _ args _ => (Core.CallArg.getInputExprs args).foldl f acc
  | _ => acc

/-- Whether the command reads or writes a local of `gone` (a kept command, `procedure`'s check). -/
def Cmd.touches (gone : Std.HashSet String) (c : Convert.Cmd) : Bool :=
  Cmd.foldReads (fun b e => b || foldLocals (fun b x _ => b || gone.contains x) false e) false c ||
    (Core.Command.modifiedOrDefinedVars c).any (gone.contains ·.name)

/-- The locals the commands `cmds` modify or define. -/
def cmdsWrites (cmds : Array Convert.Cmd) : List String :=
  cmds.toList.flatMap fun c => (Core.Command.modifiedOrDefinedVars c).map (·.name)

/-- A pending value: the expression its command assigns (its operands built through the map),
that command's position among the block's commands, and its entry among the map's. -/
structure Pending where
  expr : Expr
  cmd : Nat
  entry : Nat

/-- **The operand map** of a block: the pure values pending, each read in place at its one use.  A
value read where `once` holds (`InPlace.read`) is *dropped*: its expression stands at the use, its
command not emitted; read otherwise, it *leaves pending*, its command kept.  A value read in place
into another pending one is *absorbed* by it.  A write of a local *kills* each entry that reads it
itself (`readers`) and each above it (`InPlace.written`): a killed entry is read as its local. -/
structure InPlace where
  pending : Std.HashMap ValId Pending := {}
  absorber : Array (Option Nat) := #[]
  killed : Array Bool := #[]
  /-- By state variable's or cell's local: the entries whose own command reads it. -/
  readers : Std.HashMap String (Array Nat) := {}
  /-- The positions of the commands of the values dropped. -/
  dropped : Std.HashSet Nat := {}
  /-- The locals read as such, not in place. -/
  plain : Std.HashSet String := {}

/-- **The value `v` read at a use** that reads it once where `once` holds: its expression and its
entry if it is pending and not killed, `v` then dropped; else nothing, and `v` leaves pending. -/
def InPlace.read (P : InPlace) (v : ValId) (once : Bool) : Option (Expr × Nat) × InPlace :=
  match P.pending[v]? with
  | none => (none, P)
  | some p =>
    let P := { P with pending := P.pending.erase v }
    if once && !P.killed.getD p.entry false then
      (some (p.expr, p.entry), { P with dropped := P.dropped.insert p.cmd })
    else (none, P)

/-- The entry `i` killed, and each above it, absorber by absorber, to the first already killed. -/
def InPlace.kill (P : InPlace) : Nat → Nat → InPlace
  | 0, _ => P
  | fuel + 1, i =>
    if P.killed.getD i true then P
    else
      let P := { P with killed := P.killed.set! i true }
      match P.absorber.getD i none with
      | some j => P.kill fuel j
      | none => P

/-- **The map after a command that writes the locals `ys`**: every entry that reads one of them,
itself or through what it absorbed, killed; each reader list cleared once read. -/
def InPlace.written (P : InPlace) (ys : List String) : InPlace :=
  ys.foldl (init := P) fun P y =>
    let P := (P.readers.getD y #[]).foldl (fun P i => P.kill P.killed.size i) P
    { P with readers := P.readers.erase y }

/-- **The map with the value `v` pending**, assigned `e` by the block's command at `cmd`: it absorbs the
entries `read` in place into `e`, and its own command reads the locals `reads` that a write can change. -/
def InPlace.add (P : InPlace) (v : ValId) (e : Expr) (cmd : Nat) (read : List Nat)
    (reads : List String) : InPlace :=
  let n := P.killed.size
  let P := { P with pending := P.pending.insert v { expr := e, cmd, entry := n }
                    absorber := read.foldl (fun a i => a.set! i (some n)) (P.absorber.push none)
                    killed := P.killed.push false }
  reads.foldl (fun P y => { P with readers := P.readers.insert y ((P.readers.getD y #[]).push n) }) P

/-- The map with the pending value `v`'s entry also killed by a write of the local `y`. -/
def InPlace.watch (P : InPlace) (v : ValId) (y : String) : InPlace :=
  match P.pending[v]? with
  | some p => { P with readers := P.readers.insert y ((P.readers.getD y #[]).push p.entry) }
  | none => P

/-- The locals an operation's own command reads besides its operands: a state variable's read
its local, now or at the call; a cell's read the cell's; an initial value what it names. -/
def directReads {sig : Sig} {β : Type} (o : Op env sig) (site : sig.Args env β) : List String :=
  match sig, o, site with
  | _, .varGet v, _ => [stateVarLocal v.name, (Core.CoreIdent.mkOld (stateVarLocal v.name)).name]
  | _, .cellGet, (x, _) => [x]
  | _, .initial _, e => foldLocals (fun acc x _ => x :: acc) [] e
  | _, _, _ => []

/-- How many times the procedure's body reads each of its locals: its operations' operands, its
binders' captures and triggers, its loop heads' captures, its terminators' operands. -/
def Proc.uses (p : Proc env) : Array Nat :=
  let bump (acc : Array Nat) (i : Nat) : Array Nat := acc.modify i (· + 1)
  p.blocks.toArray.foldl (init := Array.replicate p.Λ.length 0) fun acc bp =>
    let acc := bp.heads.foldl (fun acc hd => hd.actuals.idxs.foldl bump acc) acc
    let acc := bp.cmds.foldl (init := acc) fun acc c => match c with
      | .op _ _ _ _ site => (Sig.Args.operands site).foldl (fun acc i => bump acc i.val) acc
      | .quant _ _ _ _ _ _ _ _ actuals triggers => (actuals.idxs ++ triggers.idxs).foldl bump acc
      | .lit .. | .skip _ => acc
    match bp.term with
    | .ret x | .branch x _ _ => bump acc x.val
    | .goto _ | .unreachable => acc

/-! ## Procedures -/

/-- The Core expression of a clause scope's slot. -/
def omegaExpr (nameOf : ValId → String) (sl : Slot) : Expr :=
  match sl.src with
  | .value v => var { name := nameOf v, ty := sl.sort }
  | .state n false => var { name := stateVarLocal n, ty := sl.sort }
  | .state n true => atCallVar { name := stateVarLocal n, ty := sl.sort }
  | .result => var { name := outputName, ty := sl.sort }

/-- What the fold of a procedure reads, constant over it. -/
structure ProcCx (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] (α : Type) where
  E : FnEnv env α
  O : Out α
  blocksOf : Std.HashMap Label (Block env α)
  R : RdCtx env α
  p : Proc env
  name : String
  labelOf : Array String
  uses : Array Nat
  /-- Each value's literal, the module's (`FnEnv.constV?`). -/
  lits : ValId → Option Const
  exits : Array (ExitCheck α)
  /-- The procedure's locals, by position. -/
  slots : Array Slot

/-- What the fold of the procedure `p` reads, its exits' assertions yet to be made. -/
def ProcCx.ofProc (E : FnEnv env α) (O : Out α) (blocksOf : Std.HashMap Label (Block env α))
    (p : Proc env) : ProcCx env α :=
  { E, O, blocksOf, p, name := procedureName E.fn.name
    R := { nameOf := E.local, unit := E.unit, info := infoAt blocksOf E.fn.info }
    labelOf := p.blocks.toArray.map (labelName ·.label.name), uses := p.uses, exits := #[]
    lits := E.constV?, slots := p.Λ.toArray }

/-- **The operand at the local `j`**, read once where `once` holds: a literal at its use, a pending
value's expression, else its local; with the entry read in place, if one is, and the map after. -/
def ProcCx.operand [Core.Target env] (X : ProcCx env α) (P : InPlace) (j : Nat) (once : Bool) :
    (Expr × Option Nat) × InPlace :=
  match X.slots[j]? with
  | some { src := .value v, sort } => match X.lits v with
    | some k => match Lit.of k with
      | .ok l => ((l.expr (env := env), none), P)
      | .error _ => ((boolLit false, none), P)  -- the match refused every literal Core has no value of
    | none => match P.read v once with
      | (some (e, i), P) => ((e, some i), P)
      | (none, P) => ((var { name := X.E.local v, ty := sort }, none), { P with plain := P.plain.insert (X.E.local v) })
  | some { src := .state n _, sort } => ((var { name := stateVarLocal n, ty := sort }, none), P)
  | _ => ((boolLit false, none), P)

/-- The locals `js` read where no use reads them once: each pending one leaves pending. -/
def ProcCx.force [Core.Target env] (X : ProcCx env α) (P : InPlace) (js : List Nat) : InPlace :=
  js.foldl (fun P j => (X.operand P j false).2) P

/-- What one step of a body makes: its commands, unfiltered; its rows; its local declared ahead. -/
structure Slice (env : Env Unit) (α : Type) where
  cmds : Array Convert.Cmd := #[]
  rows : Array (Statement α) := #[]
  ahead : Option (ValDecl env × α) := none

/-- **One command of a block's body**, in the entry where `inEntry`, its commands from the
block's position `at_` on, with the map `P`: its slice and the map after it. -/
def cmdStep [Core.Target env] (X : ProcCx env α) (bp : PBlock env X.p.Λ X.p.n) (b : Block env α)
    (inEntry : Bool) (at_ : Nat) (P : InPlace) (c : Cmd env X.p.Λ) : FM (Slice env α × InPlace) := do
  let E := X.E
  let fn := E.fn
  match c with
  | .lit _ v _ => pure ({}, P.written [E.local v])
  | .skip _ => pure ({}, P)
  | .op pos dst _ o site =>
    let some { src := .value v, sort } := X.slots[dst.val]? | fail (.internal "a command into no value")
    -- The instruction gives the annotation and the declaration's type, for a default.
    let some ins := b.instrs[pos]? | fail (.internal "a command of no instruction")
    let res := ins.result
    let τ := sort
    let counts := readCounts (fun i => ((X.slots[i]?).map (·.sort)).getD .bool) o site τ
    -- Each operand through the map, the ones the form reads once in place.
    let (built, P, read, locals) := (Sig.Args.operands site).foldl
      (init := (({} : Std.HashMap Nat Expr), P, ([] : List Nat), ([] : List String)))
      fun (built, P, read, locals) j =>
        if built.contains j.val then (built, P, read, locals)
        else
          let ((e, i), P) := X.operand P j.val (counts.getD s!"$operand{j.val}" 0 == 1)
          let locals := match i, e with
            | none, .fvar _ y _ => y.name :: locals
            | _, _ => locals
          (built.insert j.val e, P, i.toList ++ read, locals)
    let defn := o.emit τ (Sig.Args.map (fun j => built.getD j.val (boolLit false)) site)
    let (is, decl, ss) := stepCmds E.unit fn.name inEntry (E.local v) res sort (E.isUsed v) ins.info defn #[]
    let typed := match ins with
      | .apply _ _ r _ args .. => (E.info r args.size).typed
      | _ => false
    -- Added before the command's writes, which kill it at once if it reads what it writes.
    let P := match defn, assigned is with
      | .value _, some e =>
        if typed && X.uses.getD dst.val 0 == 1 && typeOf? [] e == some sort then
          P.add v e at_ read (directReads o site ++ locals)
        else P
      | _, _ => P
    -- Its own local's later write, a redefinition or a cell's, kills it too.
    let P := (P.written (E.local v :: cmdsWrites is)).watch v (E.local v)
    return ({ cmds := is.map (withMetaData (X.O.origin ins.info)), rows := ss
              ahead := decl.map (·, ins.info) }, P)
  | .quant pos dst _ free index sort _ body actuals triggers =>
    let some { src := .value v, .. } := X.slots[dst.val]? | fail (.internal "a binder into no value")
    let some ins := b.instrs[pos]? | fail (.internal "a command of no instruction")
    let res := ins.result
    let P := X.force P (actuals.idxs ++ triggers.idxs)
    let operand (j : Nat) : Expr := (X.operand {} j false).1.1
    let x := E.local index
    let vals := #[({ expr := var { name := x, ty := sort } } : Bound)] ++
      actuals.idxs.toArray.map fun j => { expr := operand j }
    let RB : RdCtx env α := { X.R with inBinder := true }
    let (needs, ret) ← located bp.label pos (readRegion RB s!"{X.name}${E.local v}" body vals {})
    let ts ← located bp.label pos (triggerValues X.R
      s!"{X.name}${E.local v}" x sort triggers fun j => { expr := operand j })
    let (bn, bv) := quantify free x sort needs ret ts
    let (is, decl, ss) := stepCmds E.unit fn.name inEntry (E.local v) res .bool (E.isUsed v)
      ins.info (.applied bn.parts bv.expr) bn.sites
    return ({ cmds := is.map (withMetaData (X.O.origin ins.info)), rows := ss
              ahead := decl.map (·, ins.info) }, P.written (E.local v :: cmdsWrites is))

/-- **A loop invariant leading a block**, read as a checked clause after the gaps before it
(`gaps`, with their sites): its items, each with its label, and the gaps after it. -/
def headStep [Core.Target env] (X : ProcCx env α) (bp : PBlock env X.p.Λ X.p.n)
    (gaps : Expr × Array (Role × α)) (hd : Head env X.p.Λ) :
    FM (Array (Item α × String) × (Expr × Array (Role × α))) := do
  let fn := X.E.fn
  let hinfo := X.R.info bp.label hd.pos
  let supplier := X.O.supplier hinfo
  let (needs, ret) ← located bp.label hd.pos do
    readRegion { X.R with source := supplier == .source, checked := true }
      s!"{X.name}${X.E.local hd.result}" hd.region
      (hd.actuals.idxs.toArray.map fun j => { expr := (X.operand {} j false).1.1 }) {}
  if let some (kind, _) := needs.parts.find? (·.1 != .fault) then
    located bp.label hd.pos (fail (.invariantNeeds ((fn.names[hd.result.id]?).getD .base) kind))
  let d := needs.defined
  let pv := (ret.map (·.expr)).getD (boolLit false)
  let items ← (headItems supplier hd.result hinfo gaps.1 d pv gaps.2 needs.sites).mapM fun item =>
    return (item, ← located bp.label hd.pos (labelOr (resultLabel fn item.result (.asserts item.supplier.kind))))
  let gaps := if supplier == .gap then (conj gaps.1 (conj d pv), gaps.2 ++ needs.sites) else gaps
  return (items, gaps)

/-- **A block's terminator**, with the map `P`: its commands, its transfer and its rows; its
operand, a return's or a branch's condition, read once through the map. -/
def termStep [Core.Target env] (X : ProcCx env α) (bp : PBlock env X.p.Λ X.p.n) (b : Block env α)
    (P : InPlace) :
    FM (Array Convert.Cmd × Imperative.DetTransferCmd String Core.Expression × Array (Statement α) × InPlace) :=
  located bp.label b.instrs.size do
  let fn := X.E.fn
  let termInfo := b.term.info
  match bp.term with
  | .ret v =>
    let ((e, _), P) := X.operand P v.val true
    let checked ← X.exits.mapM fun x => return (x, ← labelOr (exitLabel fn x.index bp.label))
    return (#[withMetaData (X.O.origin termInfo) (setCmd outputName (.det e))] ++
        checked.map (fun (x, label) => withMetaData x.md (assertCmd label x.expr)),
      .finish md,
      checked.flatMap fun (x, label) =>
        (pathRows X.name label .command x.sites).push
          { procedure := X.name, label, role := .asserts .property, place := .command, origin := x.origin },
      P)
  | .goto t => return (#[], .goto (X.labelOf.getD t.val "") md, #[], P)
  | .branch c t f =>
    let ((e, _), P) := X.operand P c.val true
    return (#[], .condGoto e (X.labelOf.getD t.val "") (X.labelOf.getD f.val "") md, #[], P)
  | .unreachable =>
    let role : Role := .asserts .fault
    let site := terminatorLabel fn.name bp.label.name role
    return (#[withMetaData (X.O.origin termInfo) (role.cmd site (boolLit false))], .finish md,
      #[{ procedure := X.name, label := site, role, place := .command, origin := termInfo }], P)

/-- **The block's commands but the values' read in place** (`InPlace.dropped`), and their locals. -/
def dropRead (cmds : Array Convert.Cmd) (dropped : Std.HashSet Nat) :
    Array Convert.Cmd × Std.HashSet String :=
  if dropped.isEmpty then (cmds, {}) else
  let gone := dropped.fold (init := ({} : Std.HashSet String)) fun acc i =>
    match (cmds[i]? : Option Convert.Cmd) with
    | some (.cmd (.init y ..)) | some (.cmd (.set y ..)) => acc.insert y.name
    | _ => acc
  ((cmds.zipIdx.filter fun (_, i) => !dropped.contains i).map (·.1), gone)

/-- What a block of a procedure becomes: its Core block, its rows, its loop heads' catalog, the
locals it declares ahead and those of its values read in place. -/
structure BlockOut (env : Env Unit) (α : Type) where
  block : String × Imperative.DetBlock String Convert.Cmd Core.Expression
  rows : Array (Statement α)
  catalog : Array Invariant
  ahead : Array (ValDecl env × α)
  inlined : Std.HashSet String
  /-- The locals its commands read as such (`InPlace.plain`). -/
  plainReads : Std.HashSet String

/-- **A block of a procedure as Core**: its invariants' items, commands and terminator through one
operand map, then the commands of the values read in place dropped (`dropRead`). -/
def blockStep [Core.Target env] (X : ProcCx env α) (bi : Fin X.p.n) : FM (BlockOut env α) := do
  let bp := X.p.blocks[bi]
  let inEntry := bi.val == 0
  let some b := X.blocksOf[bp.label]? | fail (.internal "a block of no label")
  let (items, _) ← bp.heads.foldlM (init := (#[], (boolLit true, #[]))) fun (items, gaps) hd => do
    let (is, gaps) ← headStep X bp gaps hd
    return (items ++ is, gaps)
  let headCmds : Array Convert.Cmd := items.map fun (item, label) =>
    withMetaData (X.O.origin item.info) (assertCmd label item.expr)
  -- The loop invariants read their captures as locals.
  let P₀ := X.force {} (bp.heads.toList.flatMap (·.actuals.idxs))
  let (cmds, rows, ahead, P) ← bp.cmds.foldlM (init := (headCmds, #[], #[], P₀))
    fun (cmds, rows, ahead, P) c => do
      let (sl, P) ← cmdStep X bp b inEntry cmds.size P c
      return (cmds ++ sl.cmds, rows ++ sl.rows, ahead ++ sl.ahead.toArray, P)
  let (tcmds, transfer, trows, P) ← termStep X bp b P
  let (cmds, inlined) := dropRead cmds P.dropped
  let label := X.labelOf.getD bi.val ""
  let hrows := items.foldl (init := rows ++ trows) fun acc (item, l) =>
    let role : Role := .asserts item.supplier.kind
    (acc.push { procedure := X.name, label := l, role, place := .invariant item.supplier, origin := item.info }) ++
      pathRows X.name l (.invariant item.supplier) item.sites |>.push
        { procedure := X.name, label := l, role, place := .command, origin := item.info }
  let catalog := items.mapIdx fun k (item, l) =>
    { procedure := X.name, head := label, index := k, label := l
      supplier := item.supplier, origin := X.O.origin item.info }
  return { block := (label, { cmds := (cmds ++ tcmds).toList
                              transfer := transferWithMetaData (X.O.origin b.term.info) transfer
                              md := items.foldl (init := .empty) fun m (item, _) =>
                                m.pushElem (.label Imperative.MetaData.loopInvariantKey) (.expr item.expr) })
           rows := hrows, catalog, ahead, inlined, plainReads := P.plain }

/-- The function an expression applies and its arguments, if it is an application of one. -/
def appOf : Expr → Option (String × List Expr)
  | .op _ f _ => some (f.name, [])
  | .app _ g a => (appOf g).map fun (f, as) => (f, as ++ [a])
  | _ => none

/-- **Whether the value `value` holds only where the domain `parts` does**: it is a value
function of `made` applied at its input sorts, each part one of that helper's domain functions
(`HelperFn.applies`) applied the same way, to the same arguments. -/
def subsumes (made : Array HelperFn) (parts : List Expr) (value : Expr) : Bool :=
  (appOf value).any fun (f, args) => (made.find? (·.name == f)).any fun h =>
    let call (g : String) := applySorted g (h.inputs.map (·.2)) .bool args
    value == call f && (h.applies.any fun fs => parts.all fun p => fs.any (p == call ·))

/-- **A clause of a procedure as Core**, the `ensures` one where `isEnsures`, at position `i`: its
label, check and rows, and the assertion a checked `ensures` clause makes at each exit. -/
def clauseStep [Core.Target env] (X : ProcCx env α) (isEnsures : Bool) (i : Nat)
    (c : PClause env X.p.Ω) :
    FM (String × Core.Procedure.Check × Array (Statement α) × Option (ExitCheck α)) := do
  let fn := X.E.fn
  let clauses := if isEnsures then fn.contract.ensures else fn.contract.requires
  let entryInfo := ((clauses[i]? >>= (·.region.blocks[0]?)).map (·.info)).getD fn.info
  let site := (if isEnsures then "ensures" else "requires") ++ s!".{i}"
  let args := (c.args.idxs ++ c.caps.idxs).toArray.map fun j =>
    ({ expr := omegaExpr X.E.local (X.p.Ω.getD j default) } : Bound)
  let n₀ := (← get).size
  let (needs, ret) ← readRegion { X.R with checked := !c.free } s!"{X.name}${site}" c.region args {}
  let made := (← get).extract n₀
  let unchecked := !isEnsures && !fn.extern && !c.free
  if unchecked && !needs.total .unmodelled then fail (.requiresUnmodelled i)
  let label ← labelOr (if isEnsures then ensuresLabel fn i else requiresLabel fn i)
  let value := (ret.map (·.expr)).getD (boolLit false)
  -- A checked clause whose value applies its domain checks the value alone, each argument once.
  let expr := if c.free then implies needs.defined value
    else if subsumes made (needs.parts.map (·.2)) value then value else conj needs.defined value
  let role : Role := if isEnsures then (if c.free then .assumes .specification else .asserts .property)
    else .asserts (if fn.extern then .property else .fault)
  let place : Place := if isEnsures then .postcondition else .precondition
  let rows := (pathRows X.name label place needs.sites).push
    { procedure := X.name, label, role, place, origin := entryInfo }
  let exit : Option (ExitCheck α) := if c.free || !isEnsures then none else
    some { index := i, expr, md := X.O.origin entryInfo, origin := entryInfo, sites := needs.sites }
  return (label, { expr, attr := if c.free then .Free else .Default, md := X.O.origin entryInfo },
    rows, exit)

/-- **A procedure as Core**, its rows, loop heads' catalog and locals declared ahead, its helpers
in the fold's state: its clauses, then each block, the entry declaring the locals ahead. -/
def procedure [Core.Target env] (E : FnEnv env α) (O : Out α) (blocksOf : Std.HashMap Label (Block env α))
    (defaults₀ : Std.HashMap (TypeExpr env) (Option Expr)) (p : Proc env) :
    FM (Procedure α × Std.HashMap (TypeExpr env) (Option Expr)) := do
  let fn := E.fn
  let X₀ := ProcCx.ofProc E O blocksOf p
  let req ← p.requires.zipIdx.mapM fun (c, i) => clauseStep X₀ false i c
  let ens ← p.ensures.zipIdx.mapM fun (c, i) => clauseStep X₀ true i c
  let X := { X₀ with exits := ens.filterMap (·.2.2.2) }
  let outs ← (List.finRange p.n).toArray.mapM (blockStep X)
  let inlined : Std.HashSet String := outs.foldl (fun acc o => acc.union o.inlined) {}
  let ahead := outs.flatMap (·.ahead)
  -- The entry starts with each local declared ahead, without a value.
  let kept := ahead.filter fun (d, _) => !inlined.contains (E.local d.id)
  let sortOfV (d : ValDecl env) : Srt := match E.sortV? d.id with
    | some s => s
    | none => E.sortOf d.type
  let prologue := kept.map fun (d, i) =>
    withMetaData (O.origin i) (.cmd (.init (ident (E.local d.id)) (.forAll [] (sortOfV d)) .nondet md))
  let blocks := outs.map (·.block)
  -- No local read as such, no kept command's reads or writes, no branch is one a read in place dropped.
  if outs.any (·.plainReads.toList.any inlined.contains) ||
      blocks.any fun (_, blk) => blk.cmds.any (Cmd.touches inlined) || match blk.transfer with
        | .condGoto c .. => foldLocals (fun b x _ => b || inlined.contains x) false c | _ => false then
    fail (.internal "a command reads or writes a value read in place")
  let blocks := match blocks[0]? with
    | some (l, e) => blocks.set! 0 (l, { e with cmds := prologue.toList ++ e.cmds })
    | none => blocks
  -- Each type's placeholder once in the program.
  let (defaults, aheadVals) ← kept.foldlM (init := (defaults₀, #[])) fun (defaults, vals) (d, _) => do
    match defaults[d.type]? with
    | some v => return (defaults, vals.push (E.local d.id, v))
    | none =>
      let value : M Expr := tryCatch (defaultOf E.policy E.init d.type) fun e => do
        let some pl := Core.placeholders d.type | throw e
        placeholderExpr (sortOfV d) pl
      let v ← tryCatch (some <$> value) fun _ => pure none
      return (defaults.insert d.type v, vals.push (E.local d.id, v))
  let vars := E.taken.toList.map fun (v, w) => ((ident (stateVarLocal v.name), E.sortOf v.type), w)
  return ({
    procedure := {
      header := { name := ident X.name, typeArgs := []
                  inputs := fn.params.toList.map (fun d => (ident (E.local d.id), E.sortOf d.type)) ++
                    vars.map (·.1)
                  outputs := (vars.filter (·.2)).map (·.1) ++ [(ident outputName, E.sortOf fn.retType)] }
      spec := { preconditions := req.toList.map (fun (l, c, _) => (l, c)),
                postconditions := ens.toList.map (fun (l, c, _) => (l, c)) }
      body := match p.blocks.toArray[0]? with
        | some entry => .cfg { entry := labelName entry.label.name, blocks := blocks.toList } true
        | none => .abstract }
    invariants := outs.flatMap (·.catalog)
    statements := req.flatMap (·.2.2.1) ++ ens.flatMap (·.2.2.1) ++ outs.flatMap (·.rows)
    ahead := aheadVals }, defaults)

/-- **A function with a definition as Core**: its body read as one expression of its formals,
its domain its preconditions; its formals and domain for its uses; its rows: each downcast in it is
a trusted row of the definition (`Place.definition`), taken as known. -/
def definition [Core.Target env] (E : FnEnv env α) (blocksOf : Std.HashMap Label (Block env α)) (d : Def env) :
    FM (Core.Function × Defined × Array (Statement α)) := do
  let fn := E.fn
  let name := procedureName fn.name
  let formals := d.formals.map fun sl => (ident (paramName E.local sl), sl.sort)
  let R : RdCtx env α := { nameOf := E.local, unit := E.unit, info := infoAt blocksOf fn.info }
  let (needs, ret) ← readRegion R name d.body
    (formals.toArray.map fun (x, ty) => { expr := var { name := x.name, ty } }) {}
  let some body := ret.map (·.expr) | fail (.internal "every path of the body ends in `unreachable`")
  let entryInfo := ((fn.blocks[0]?).map (·.info)).getD fn.info
  return ({ name := ident name, inputs := formals, output := d.ret, body := some body
            preconditions := needs.parts.map fun (_, expr) => { expr, md := dynLoc } },
    { formals := formals.map (·.1), domain := needs.parts, ins := formals.map (·.2), ret := d.ret },
    needs.parts.toArray.map (fun (kind, _) =>
        { procedure := name, label := name, role := .asserts kind, place := .domain, origin := entryInfo }) ++
      pathRows name name .definition needs.sites)

/-! ## The program -/

/-- **What a conversion is asked.** -/
structure Job (env : Env Unit) [base ≼ env] [Core.Target env] (α : Type) where
  stage : Lower.Stage env α Boundary
  onlyUsedTypes : Bool
  definable : Name → Bool
  origin : α → Imperative.MetaData Core.Expression
  supplier : α → Core.Supplier

/-- The job's module. -/
abbrev Job.m [Core.Target env] (q : Job env α) : Module.Raw env α := q.stage.module.raw

/-- The job's annotations' metadata and suppliers. -/
def Job.out [Core.Target env] (q : Job env α) : Out α := { origin := q.origin, supplier := q.supplier }

/-- **What the program-level checks establish** (`checks`), the ABI included: the functions with
definitions, in their definable order, each as the pivot. -/
structure Checked (env : Env Unit) [base ≼ env] [Core.Vocab.env ≼ env] (α : Type) where
  vars : Lower.StateUse env
  state : Array StateParam
  T : Tables env
  getters : Std.HashMap Name (Lower.StateVar env)
  externs : Std.HashSet Name
  supplier : α → Core.Supplier
  reach : Reach
  defs : Array (Def env) := #[]
  defined : Std.HashMap Name Defined := {}

/-- **What a function reads to be elaborated, matched and folded**, a function of the job, the
checks and the function: its values' sorts, literals and cells, read off its blocks at any depth,
the state variables it takes, and the functions with definitions. -/
def fnEnv [Core.Target env] (C : Checked env α) (fn : Func env α) : FnEnv env α :=
  let policy := Core.Target.policy env
  let n := fn.names.size
  -- One scan of the blocks: each value's sort, literal and cell.
  let sorts0 := fn.params.foldl (fun acc p => acc.setIfInBounds p.id.id (some (coreType p.type)))
    (Array.replicate n none)
  let (sorts, consts, cells, size) := fn.allBlocks.foldl (init := (sorts0, Array.replicate n none,
      Array.replicate n false, 0)) fun (ss, ks, cs, size) b =>
    let ss := b.params.foldl (fun ss p => ss.setIfInBounds p.id.id (some (coreType p.type))) ss
    b.instrs.foldl (init := (ss, ks, cs, size + b.instrs.size + 1)) fun (ss, ks, cs, size) i =>
      let d := i.result
      match i, cellType i with
      | .const _ _ c, _ =>
        (ss.setIfInBounds d.id.id (some (coreType d.type)), ks.setIfInBounds d.id.id (some c), cs, size)
      | _, some (_, τ) => (ss.setIfInBounds d.id.id (some (coreType τ)), ks, cs.setIfInBounds d.id.id true, size)
      | _, none => (ss.setIfInBounds d.id.id (some (coreType d.type)), ks, cs, size)
  let taken := C.vars.params fn.name
  let names := fn.names.map valueName
  { fn, T := C.T, policy, init := policy.initializer env, sorts, consts, defined := C.defined
    externs := C.externs, vars := C.vars, getters := C.getters, taken, cells, names
    used := .ofList (fn.allBlocks.flatMap (·.uses.toList))
    supplier := C.supplier, reach := C.reach
    unit := Lit.unit.expr (env := env)
    inout := taken.foldl (fun acc (v, out) => if out then acc.insert v.name else acc) {}
    fuel := 4 * (size + 1) }

/-- A value is used exactly when a block of the function, at any depth, uses it. -/
theorem fnEnv_isUsed [Core.Target env] (C : Checked env α) (fn : Func env α) (v : ValId) :
    (fnEnv C fn).isUsed v = true ↔ v ∈ fn.allBlocks.flatMap (·.uses.toList) := by
  simp [fnEnv, FnEnv.isUsed, Std.HashSet.contains_ofList]

/-- The blocks of a function, by their labels. -/
def blocksOf (fn : Func env α) : Std.HashMap Label (Block env α) :=
  fn.allBlocks.foldl (fun acc b => acc.insert b.label b) {}

/-- `act` of the function `fn`, its refusals located at it, and the helpers it makes. -/
def runFn {β : Type} (fn : Func env α) (act : FM β) : Except Error (β × Array HelperFn) :=
  (act.run #[]).run { function := fn.name }

/-- **The functions with definitions**, in the definable order: each candidate calling only those
before it (`unfoldableGiven`) whose folded body's domain has at most one kind. -/
def definitions [Core.Target env] (q : Job env α) (C : Checked env α) :
    Except Error (Array (Def env) × Std.HashMap Name Defined) := do
  let unfolded := unfoldable (q.m.funcs.filter fun fn => q.definable fn.name && Lower.stateless C.vars.vars fn)
  let mut defs : Array (Def env) := #[]
  let mut kept : Array Name := #[]
  let mut defined : Std.HashMap Name Defined := {}
  for fn in unfolded do
    unless unfoldableGiven kept fn do continue
    let E := fnEnv { C with defined } fn
    let ((d, _, dd, _), _) ← runFn fn do
      let d ← elabDef E
      matchDef E d
      return (d, ← definition E (blocksOf fn) d)
    -- Each kind has one part (`Domain`): of several, a use would report the first kind's.
    if dd.domain.length ≤ 1 then
      defs := defs.push d
      kept := kept.push fn.name
      defined := defined.insert fn.name dd
  return (defs, defined)

/-- **The program-level checks**: the state use; no handle in a function's signature, state or
values; the state variables' initial values; and the functions with definitions (`definitions`). -/
def checks [Core.Target env] (q : Job env α) : Except Error (Checked env α) := do
  let m := q.m
  let error (reason : Reason) : Error := { function := m.name, reason }
  let policy := Core.Target.policy env
  let vars ← match Lower.stateUse m with
    | .ok u => pure u
    | .error g => throw (error (.stateVarType g.name))
  let getterNames : Std.HashSet Name := .ofList (vars.vars.toList.map (·.get))
  unless getterNames.size == vars.vars.size do throw (error (.internal "two state variables have one read"))
  let varNames : Std.HashSet String := .ofList (vars.vars.toList.map (·.name))
  unless varNames.size == vars.vars.size do throw (error (.internal "two state variables have one name"))
  let reach := Reach.of env
  for fn in m.funcs do
    if holdsHandleSig reach vars fn then throw { function := fn.name, reason := .handleSignature }
    if let some (v, point) := handleValue? reach fn then
      throw { function := fn.name, point, reason := .handleValue ((fn.names[v.id]?).getD .base) }
  let state ← vars.vars.mapM fun v => do
    let initial ← (defaultOf policy (policy.initializer env) v.type).run { function := m.name }
    return ({ ident := stateVarLocal v.name, type := coreType v.type, initial } : StateParam)
  let C : Checked env α := {
    vars, state, T := targetTables env vars
    getters := vars.vars.foldl (fun acc v => acc.insert v.get v) {}
    externs := .ofList (m.funcs.toList.filter (·.extern) |>.map (·.name)), supplier := q.supplier
    reach }
  let (defs, defined) ← definitions q C
  return { C with defs, defined }

/-- Whether the checks made the function `fn` a definition. -/
def Checked.isDef (C : Checked env α) (fn : Func env α) : Bool := C.defined.contains fn.name

/-- **The module as the pivot**: the definitions the checks decided, then every other function
as a procedure, in the module's order, once it has none of the refusals elaboration assumes. -/
def elabProgram [Core.Target env] (q : Job env α) (C : Checked env α) : Except Error (Program env) := do
  let procs ← (q.m.funcs.filter (!C.isDef ·)).mapM fun fn =>
    let E := fnEnv C fn; (·.1) <$> runFn fn (procRefusals E *> elabProc E)
  return { defs := C.defs, procs }

/-- **The pivot is the module's** (`matchDef`, `matchProc`): its definitions the checks decided, in
their order, each its function's body, and each procedure its function, in order. -/
def matchProgram [Core.Target env] (q : Job env α) (C : Checked env α) (P : Program env) :
    Except Error Unit := do
  let funcs : Std.HashMap Name (Func env α) := q.m.funcs.foldl (fun acc fn => acc.insert fn.name fn) {}
  let fnOf (n : Name) : Except Error (Func env α) := match funcs[n]? with
    | some fn => pure fn
    | none => throw { function := n, reason := .internal "the pivot names no function of the module" }
  unless P.defs.map (·.name) == C.defs.map (·.name) do
    throw { function := q.m.name, reason := .internal "the pivot has other definitions" }
  for d in P.defs do
    let fn ← fnOf d.name
    discard <| runFn fn (matchDef (fnEnv C fn) d)
  let procs := q.m.funcs.filter (!C.isDef ·)
  unless procs.size == P.procs.size do
    throw { function := q.m.name, reason := .internal "the pivot has other procedures" }
  for (fn, p) in procs.zip P.procs do discard <| runFn fn (matchProc (fnEnv C fn) p)

/-- The base's operations on `Except`, by name. -/
def exceptOps : List Name :=
  [.str (.str .base "base") "ok", .str (.str .base "base") "error", Core.Vocab.isOk.name,
    Core.Vocab.isError.name, Core.Vocab.getOk_value.name, Core.Vocab.getError_err.name]

/-- **The datatypes an application of `r` to `n` operands into `d` reads**, by
`Tables.classify`: a constructor's result's, a tester's, a guarded selector's, an initial value's;
by name, the base's `Except` for its operations, and `Unit` for its value where `d` is `used`. -/
def opOwners (T : Tables env) {isig : InsnSig env} (r : InsnRef env isig) (n : Nat) (d : ValDecl env)
    (used : Bool) : List Name :=
  let own := match T.classify r n with
    | some ⟨_, .ctor _ _⟩ => match d.type.toRaw with
      | .app h _ => [h]
      | _ => []
    | some ⟨_, .tester c⟩ => [c.datatype]
    | some ⟨_, .selector f⟩ => [f.ctor.datatype]
    | some ⟨_, .initial data⟩ => [data]
    | _ => []
  ((if exceptOps.contains r.name then [Base.Except.name] else []) ++
    (if r.name == Base.Unit.unit.name then [Base.Unit.name] else []) ++ own).filter (· != Base.Unit.name || used)

/-- **The program declares every datatype the instruction `ins` reads** (`opOwners`), by its
datatypes' names `declared`; the machine's instructions read none.  `used`: the values used. -/
def depsAt (T : Tables env) (declared : Std.HashSet String) (used : Std.HashSet ValId) :
    Instruction env α → Bool
  | .apply _ d r _ args _ _ =>
    [Base.refNew.name, Base.refGet.name, Base.refSet.name, Base.callCode.name].contains r.name ||
    (opOwners T r args.size d (used.contains d.id)).all (declared.contains <| CoreTypes.typeName ·)
  | .const .. => true

/-- A row per part of a helper's precondition, of its kind: its value's domain, which each call
asserts first; placed at the entry block, as a definition's own parts are. -/
def helperRows (fn : Func env α) (hs : Array HelperFn) : Array (Statement α) :=
  let origin := ((fn.blocks[0]?).map (·.info)).getD fn.info
  hs.flatMap fun h => h.preconditions.toArray.map fun (kind, _) =>
    { procedure := h.name, label := h.name, role := .asserts kind, place := .domain, origin }

/-- The procedure names of the functions some function of the module calls, holding a code
constant of each (`Func.callees`): at any depth, its contract included. -/
def calledNames (m : Module.Raw env α) : Std.HashSet String :=
  .ofList (m.funcs.toList.flatMap fun fn => fn.callees.map procedureName)

/-- **An idle procedure**: it has neither a body nor a pre- or postcondition, and no function of
the module calls it (`called`, `calledNames`); a `writes` frame alone does not keep it.  It states
nothing and nothing reaches it, so the program leaves it out (`fold`). -/
def idle (called : Std.HashSet String) (pc : Core.Procedure) : Bool :=
  pc.body matches .abstract && pc.spec.preconditions.isEmpty && pc.spec.postconditions.isEmpty &&
    !called.contains pc.header.name.name

/-- **The pivot as Core**: the types, then every function, the definitions in their order each
after its helpers, then the procedures' helpers; then the procedures but the idle ones (`idle`). -/
def fold [Core.Target env] (q : Job env α) (C : Checked env α) (P : Program env) :
    Except Error (Converted α) := do
  let m := q.m
  let funcs : Std.HashMap Name (Func env α) := m.funcs.foldl (fun acc fn => acc.insert fn.name fn) {}
  let mut fns : Array Core.Function := #[]
  let mut statements : Array (Statement α) := #[]
  for d in P.defs do
    let some fn := funcs[d.name]? | throw { function := d.name, reason := .internal "the pivot names no function of the module" }
    let ((f, _, rows), helpers) ← runFn fn (definition (fnEnv C fn) (blocksOf fn) d)
    fns := fns ++ (helpers.map HelperFn.toFunction).push f
    statements := statements ++ rows ++ helperRows fn helpers
  let mut procs : Array (Procedure α) := #[]
  let mut defaults : Std.HashMap (TypeExpr env) (Option Expr) := {}
  for p in P.procs do
    let some fn := funcs[p.name]? | throw { function := p.name, reason := .internal "the pivot names no function of the module" }
    let ((pc, ds), helpers) ← runFn fn (procedure (fnEnv C fn) q.out (blocksOf fn) defaults p)
    fns := fns ++ helpers.map HelperFn.toFunction
    statements := statements ++ helperRows fn helpers
    procs := procs.push pc
    defaults := ds
  let cprocs := procs.map (·.procedure)
  -- Every local of every procedure declared once, at a ground type.
  if let some i := cprocs.findIdx? fun p => !Convert.BodyPlain p.body || !Convert.InitsDistinct p.body then
    throw { function := (P.procs[i]?.map (·.name)).getD q.m.name
            reason := .internal "a local is declared twice or at no ground type" }
  let types := if q.onlyUsedTypes then
      -- Each sort once: the functions' and procedures' and every value's.
      let add (acc : Std.HashSet Srt) (t : Srt) := acc.insert t
      let used := fns.foldl (fun acc f => f.inputs.foldl (fun acc (_, t) => add acc t) (add acc f.output)) {}
      let used := cprocs.foldl (fun acc p => (declaredTypes p).foldl add acc) used
      let used := m.funcs.foldl (init := used) fun acc fn =>
        let u : Std.HashSet ValId := fn.allBlocks.foldl (fun u b => b.uses.foldl (·.insert ·) u) {}
        let clauses := (fn.contract.requires ++ fn.contract.ensures).toList.map (·.region)
        (Block.withNestedList fn.blocks.toList ++ Region.blocksList clauses).foldl (init := acc) fun acc b =>
          (b.params.toList ++ b.instrs.toList.flatMap (·.defs)).foldl (init := acc) fun acc v =>
            if (u.contains v.id || !v.type.toRaw.isAppOf Base.Unit.name) &&
                !(v.type.toRaw.isAppOf Base.Ref.name || v.type.toRaw.isAppOf Base.Fn.name) then
              add acc (coreType v.type)
            else acc
      usedDeclarations (typeDeclsOf env) used.toList
    else typeDeclsOf env
  let declared : Std.HashSet String := .ofList (types.flatMap fun
    | .data b => b.map (·.name)
    | _ => [])
  for fn in m.funcs do
    let used := fn.usedValues
    let clauses := (fn.contract.requires ++ fn.contract.ensures).toList.map (·.region)
    unless (Block.withNestedList fn.blocks.toList ++ Region.blocksList clauses).all
        (·.instrs.all (depsAt C.T declared used)) do
      throw { function := fn.name, reason := .internal "an operation's datatype is not declared" }
  let called := calledNames m
  -- An idle procedure's name stays its own, which Core's checker, not seeing it, cannot check.
  let fnNames : Std.HashSet String := .ofList (fns.toList.map (·.name.name))
  if cprocs.any fun pc => idle called pc && fnNames.contains pc.header.name.name then
    throw { function := m.name, reason := .internal "a function has an idle procedure's name" }
  return { program := { decls := types.map (.type · md) ++ fns.toList.map (.func · md) ++
                          (cprocs.filter (!idle called ·)).toList.map (.proc · md) }
           state := C.state, approximate := q.stage.approximate
           statements := statements ++ procs.flatMap (·.statements)
           invariants := procs.flatMap (·.invariants)
           ahead := procs.flatMap fun p => p.ahead.map fun (x, e) => (p.procedure.header.name.name, x, e) }

/-- **The module as Core, through the pivot**: `checks`, then elaboration, match and fold. -/
def program [Core.Target env] (q : Job env α) : Except Error (Converted α) :=
  checks q >>= fun C => elabProgram q C >>= fun P => matchProgram q C P *> fold q C P

end

end Strata.Dyn.Pivot
