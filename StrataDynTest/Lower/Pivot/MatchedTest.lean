/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.ToyCore
meta import StrataDynTest.Lower.ToyCore
meta import all StrataDyn.Lower.Convert
meta import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# The match refuses a pivot that is not its module's

The conversion uses only what the match (`Pivot.matchProgram`) establishes of the elaborated pivot.
Here each mutant changes one thing in the pivot a module elaborates to, and the match must refuse
it with the message of the check it is named for.

The first mutants change what the conversion reads: a name, a label, an edge, an operand of the
same sort, an operation of the same signature, a state slot of the same sort, a local of the same
sort, an assertion's kind, an assumption's justification or form, a binder's or a clause's mode,
a clause's place, a loop invariant's position, a procedure too many.  Each is then folded,
bypassing the match, and the folded program compared with the original on Core's interpreter and
on its statement table.  Most move a run or a statement, so the match is what stands between them
and a wrong program; the fold refuses the others itself, or reads the changed part from the
module (a literal's value, a nested block's parameter).

The rest reach each further refusal a pivot can: its clauses, locals and clause scope, a block's
label, a jump, a literal's local, a tombstone, a region's entry, captures and instructions, a
read's sort, a cell read, an assertion in a binder, a nested edge and its parameters, a branch's
condition, an edge into a region's graph, a block in or out of the graph, and a binder's triggers.

No pivot reaches the match's other refusals.  Some read only the module, which the checks and the
elaboration accepted: an instruction's row and shape, a region's bracket depths, its labels'
uniqueness and index and its exit, a value's declared sort or cell, two values' locals, a loop invariant's
region and unused result, a binder's body, a nested block's depth.  The others compare what an
earlier comparison fixed to the module's: a block of no label, a label seen twice, or a region with
other blocks (the reader refuses a block no edge reaches, and each edge into a block names it
first), a nested block's parameter live where it is bound, an operation's typed form (each sort it
reads is a local's, a formal's or a binding's, each compared first), a float held (the original is
refused too), a code constant among a region's captures (only a definition's body reads one, and
it captures nothing), a loop invariant past its block's end.

The tables and getters are `fnEnv`'s by construction.  Clause modes and loop invariants are the
module's well-formedness, which the reader checks.  Handles and binder purity are refusals of the
checks and the match, each tested with its twin in `StrataDynTest/Lower/ConvertRefusalTest.lean`
(`handleValue`, `handleSignature`, `codeInBinder`, `notExpression`, `callInBinder`,
`atCallUneven`), a captured code constant among them (`codeInBinder`).  A read of a value its
sibling arm defines is no pivot's at all: the reader refuses the module, in a body and in a
clause (below).  Which values are cells is `fnEnv`'s by construction; a parameter that is a cell
is a handle, refused by the checks, a block's in a binder's region among them (below).  The
values' locals are distinct since their names are: a name defined twice is not read (below).
-/

namespace Strata.Dyn.PivotMatchedTest

open Strata.Dyn.ToyCore Strata.Dyn.LowerTest Strata.Dyn.Pivot

local notation "E" => CoreToy.env

/-- A module of the shape the mutants need: two clauses, a state read and write, operands of one
sort, an assertion, an assumption, a branch, and an `ensures` clause that reads the state now and
at the call. -/
meta def shapes := "module toy {
  func @toy.f(%a.0 : base.Int, %b.0 : base.Int) -> base.Int
    requires \"a is not negative\" {
      pre.0():
        %p.0 : base.Bool = core.ge(%a.0, 0)
        ret(%p.0)
    }
    requires \"b is not negative, and not above a hundred\" {
      pre.1():
        %q.0 : base.Bool = core.ge(%b.0, 0)
        %f.0 : base.Unit = core.assumeFact(%q.0)
        %q.1 : base.Bool = core.le(%b.0, 100)
        ret(%q.1)
    }
    ensures \"the count grows by a\" {
      post.0(%r.0 : base.Int):
        %now.0 : base.Int = core.varGet_count
        %cs.0 : base.Unit = core.callState
        %was.0 : base.Int = core.varGet_count
        %was.1 : base.Int = core.atCall[base.Int](%was.0)
        %grown.0 : base.Int = core.add(%was.1, %a.0)
        %ok.0 : base.Bool = core.eq(%now.0, %grown.0)
        ret(%ok.0)
    } {
    entry.0(%a.0 : base.Int, %b.0 : base.Int):
      %d.0 : base.Int = core.sub(%a.0, %b.0)
      %e.0 : base.Int = core.add(%a.0, %b.0)
      %n.0 : base.Int = core.varGet_count
      %m.0 : base.Int = core.add(%n.0, %a.0)
      %u.0 : base.Unit = core.varSet_count(%m.0)
      %c.0 : base.Bool = core.lt(%d.0, 10)
      %k.0 : base.Unit = core.assertFault(%c.0)
      %g.0 : base.Bool = core.lt(%a.0, %b.0)
      branch(%g.0) ^lo.0() ^hi.0()
    lo.0():
      ret(%d.0)
    hi.0():
      ret(%e.0)
  }
}"

/-- A loop whose head states an invariant, a free binder's value, a downcast, and a function
offered as a definition. -/
meta def heads := "module toy {
  func @toy.first(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %y.0 : base.Int = core.add(%x.0, 1)
      ret(%y.0)
  }
  func @toy.count(%n.0 : base.Int) -> base.Int {
    entry.0(%n.0 : base.Int):
      %i.0 : base.Ref(base.Int) = base.refNew[base.Int](0)
      jump ^head.0()
    head.0():
      %inv.0 : base.Unit = base.loopInvariant {
        inv.0():
          %iv.9 : base.Int = base.refGet[base.Int](%i.0)
          %nn.0 : base.Bool = core.ge(%iv.9, 0)
          ret(%nn.0)
      }
      %iv.0 : base.Int = base.refGet[base.Int](%i.0)
      %lt.0 : base.Bool = core.lt(%iv.0, %n.0)
      branch(%lt.0) ^body.0() ^done.0()
    body.0():
      %iv.1 : base.Int = base.refGet[base.Int](%i.0)
      %iv.2 : base.Int = core.add(%iv.1, 1)
      %u.0 : base.Unit = base.refSet[base.Int](%i.0, %iv.2)
      jump ^head.0()
    done.0():
      %r.0 : base.Int = base.refGet[base.Int](%i.0)
      %s.0 : base.Int = base.callCode[[base.Int], base.Int](@toy.first, %r.0)
      ret(%s.0)
  }
  func @toy.free(%c.0 : base.Int) -> base.Bool {
    entry.0(%c.0 : base.Int):
      %all.0 : base.Bool = core.forallIntFree {
        q.0(%j.0 : base.Int):
          %pj.0 : base.Bool = core.ge(%j.0, %c.0)
          %aj.0 : base.Unit = core.assertFault(%pj.0)
          ret(%pj.0)
      }
      ret(%all.0)
  }
  func @toy.unboxed(%v.0 : core.Value) -> base.Int {
    entry.0(%v.0 : core.Value):
      %b.0 : base.Bool = core.isInteger(%v.0)
      %d.0 : base.Unit = core.assumeDowncast(%b.0)
      %n.0 : base.Int = core.getInteger_value(%v.0)
      ret(%n.0)
  }
  func @toy.lit(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %k.0 : base.Int = const 1
      %y.0 : base.Int = core.add(%x.0, %k.0)
      ret(%y.0)
  }
}"

/-- A `requires` clause whose second block, which one edge enters, takes the value its entry
computes: a nested arm with a formal. -/
meta def nests := "module toy {
  func @toy.g(%x.0 : base.Int) -> base.Int
    requires {
      pre.0():
        %a.0 : base.Int = core.add(%x.0, 1)
        jump ^h.0(%a.0)
      h.0(%y.0 : base.Int):
        %ok.0 : base.Bool = core.ge(%y.0, %x.0)
        ret(%ok.0)
    } {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
}"

/-- A `requires` clause whose branch's arms join, and a binder with a trigger. -/
meta def joins := "module toy {
  func @toy.j(%x.0 : base.Int) -> base.Bool
    requires {
      pre.0():
        %c.0 : base.Bool = core.lt(%x.0, 0)
        branch(%c.0) ^l.0() ^r.0()
      l.0():
        %a.0 : base.Int = core.sub(0, %x.0)
        jump ^j.0(%a.0)
      r.0():
        jump ^j.0(%x.0)
      j.0(%m.0 : base.Int):
        %ok.0 : base.Bool = core.ge(%m.0, 0)
        ret(%ok.0)
    } {
    entry.0(%x.0 : base.Int):
      %q.0 : base.Bool = core.forallIntTrigger[base.Int] {
        q.0(%i.0 : base.Int):
          %p.0 : base.Bool = core.ge(%i.0, %x.0)
          ret(%p.0)
      } {
        t.0(%k.0 : base.Int):
          ret(%k.0)
      }
      ret(%q.0)
  }
}"

/-- The job of the module `text` (`definable` offered as definitions), what the checks
establish, and the pivot it elaborates to; or fail. -/
meta def pivotOf (text : String) (definable : List String := []) :
    IO (Pivot.Job E Info × Pivot.Checked E Info × Pivot.Program E) := do
  let m ← match ← read text with
    | .ok m => pure m
    | .error e => throw (.userError s!"does not read: {e}")
  let some s := if h : DemotedUnder Core.keepsRegions m.raw then some (Lower.Stage.first m h) else none
    | throw (.userError "not demoted")
  let .ok b := Lower.boundary s | throw (.userError "not at the boundary")
  let q : Pivot.Job E Info :=
    { stage := b, onlyUsedTypes := true, definable := offered definable,
      origin := fun _ => .empty, supplier := fun _ => .source }
  let .ok C := checks q | throw (.userError "the checks refuse it")
  let .ok P := elabProgram q C | throw (.userError "it does not elaborate")
  return (q, C, P)

/-! ## Rewriting a pivot in one place -/

/-- `xs` with the first element `f` rewrites, if one is. -/
meta def rewriteFirst {β : Type} (f : β → Option β) (xs : Array β) : Option (Array β) := Id.run do
  for h : i in [:xs.size] do
    if let some y := f xs[i] then return some (xs.set i y)
  return none

/-- `P` with its first procedure `f` rewrites rewritten. -/
meta def onProc (f : Pivot.Proc E → Option (Pivot.Proc E)) (P : Pivot.Program E) : Option (Pivot.Program E) :=
  (rewriteFirst f P.procs).map fun procs => { P with procs }

/-- `p` with its first block `f` rewrites rewritten. -/
meta def onBlock (f : {Λ : Pivot.Scope} → {n : Nat} → Pivot.PBlock E Λ n → Option (Pivot.PBlock E Λ n)) (p : Pivot.Proc E) :
    Option (Pivot.Proc E) := Id.run do
  for h : i in [:p.n] do
    if let some b := f p.blocks[i] then return some { p with blocks := p.blocks.set i b }
  return none

/-- `p` with the first command of its blocks `f` rewrites rewritten. -/
meta def onCmd (f : {Λ : Pivot.Scope} → Pivot.Cmd E Λ → Option (Pivot.Cmd E Λ)) : Pivot.Proc E → Option (Pivot.Proc E) :=
  onBlock fun b => (rewriteFirst f b.cmds).map fun cmds => { b with cmds }

mutual
/-- `b` with its first instruction `f` rewrites rewritten, at any depth of its regions. -/
meta partial def bodyOnRhs (f : {Γ : Pivot.Scope} → Pivot.Rhs E Γ → Option (Pivot.Rhs E Γ)) {G : Array Pivot.Iface} {s : Pivot.Srt} :
    {Γ : Pivot.Scope} → Pivot.Body E G s Γ → Option (Pivot.Body E G s Γ)
  | _, .bind v t rhs rest => match f rhs with
    | some r => some (.bind v t r rest)
    | none => (bodyOnRhs f rest).map (.bind v t rhs ·)
  | _, .skip rest => (bodyOnRhs f rest).map .skip
  | _, .exit x => (exitOnRhs f x).map .exit

/-- `x` with the first instruction of the blocks its arms nest `f` rewrites rewritten. -/
meta partial def exitOnRhs (f : {Γ : Pivot.Scope} → Pivot.Rhs E Γ → Option (Pivot.Rhs E Γ)) {G : Array Pivot.Iface} {s : Pivot.Srt} :
    {Γ : Pivot.Scope} → Pivot.Exit E G s Γ → Option (Pivot.Exit E G s Γ)
  | _, .jump a => (armOnRhs f a).map .jump
  | _, .branch c t e => match armOnRhs f t with
    | some t' => some (.branch c t' e)
    | none => (armOnRhs f e).map (.branch c t ·)
  | _, .unreachable => none

/-- `a` with the first instruction of the block it nests `f` rewrites rewritten. -/
meta partial def armOnRhs (f : {Γ : Pivot.Scope} → Pivot.Rhs E Γ → Option (Pivot.Rhs E Γ)) {G : Array Pivot.Iface} {s : Pivot.Srt} :
    {Γ : Pivot.Scope} → Pivot.Arm E G s Γ → Option (Pivot.Arm E G s Γ)
  | _, .nest label formals args body => (bodyOnRhs f body).map (.nest label formals args ·)
  | _, _ => none

/-- `g` with the first instruction of its blocks `f` rewrites rewritten. -/
meta partial def graphOnRhs (f : {Γ : Pivot.Scope} → Pivot.Rhs E Γ → Option (Pivot.Rhs E Γ)) {s : Pivot.Srt} :
    {G : Array Pivot.Iface} → Pivot.Graph E s G → Option (Pivot.Graph E s G)
  | _, .nil => none
  | _, .snoc rest l I body => match bodyOnRhs f body with
    | some b => some (.snoc rest l I b)
    | none => (graphOnRhs f rest).map (.snoc · l I body)
end

/-- `r` with the first instruction of its blocks `f` rewrites rewritten, its entry first. -/
meta def regionOnRhs (f : {Γ : Pivot.Scope} → Pivot.Rhs E Γ → Option (Pivot.Rhs E Γ)) {s : Pivot.Srt} {I : Pivot.Iface} :
    Pivot.Region E s I → Option (Pivot.Region E s I)
  | .mk g l entry => match bodyOnRhs f entry with
    | some e => some (.mk g l e)
    | none => (graphOnRhs f g).map (.mk · l entry)

/-- `p` with its first `requires` clause `f` rewrites rewritten, else its first `ensures` clause. -/
meta def onClause (f : {Ω : Pivot.Scope} → Pivot.PClause E Ω → Option (Pivot.PClause E Ω)) (p : Pivot.Proc E) :
    Option (Pivot.Proc E) :=
  match rewriteFirst f p.requires with
  | some requires => some { p with requires }
  | none => (rewriteFirst f p.ensures).map fun ensures => { p with ensures }

/-- `p` with the first instruction of its clauses' regions `f` rewrites rewritten, the `requires`
clauses first. -/
meta def onClauseRhs (f : {Γ : Pivot.Scope} → Pivot.Rhs E Γ → Option (Pivot.Rhs E Γ)) : Pivot.Proc E → Option (Pivot.Proc E) :=
  onClause fun c => (regionOnRhs f c.region).map fun region => { c with region }

/-- `b` read at another scope: a pivot no type allows, for the match to refuse.  The scope is an
index only, so the cast keeps the data. -/
meta unsafe def castBodyImpl {G : Array Pivot.Iface} {s : Pivot.Srt} {Γ Γ' : Pivot.Scope}
    (b : Pivot.Body E G s Γ) : Pivot.Body E G s Γ' := unsafeCast b

@[implemented_by castBodyImpl]
meta opaque castBody {G : Array Pivot.Iface} {s : Pivot.Srt} {Γ Γ' : Pivot.Scope}
    (_ : Pivot.Body E G s Γ) : Pivot.Body E G s Γ' := .exit .unreachable

/-- `xs` at other sorts, as `castBody`. -/
meta unsafe def castArgsImpl {Γ : Pivot.Scope} {ss ss' : List Pivot.Srt} (xs : Pivot.Args Γ ss) :
    Option (Pivot.Args Γ ss') := some (unsafeCast xs)

@[implemented_by castArgsImpl]
meta opaque castArgs {Γ : Pivot.Scope} {ss ss' : List Pivot.Srt} (_ : Pivot.Args Γ ss) :
    Option (Pivot.Args Γ ss') := none

mutual
/-- `b` with the first arm of its exits, at any depth of the blocks they nest, that `f` rewrites
rewritten. -/
meta partial def bodyOnArm (f : {G : Array Pivot.Iface} → {s : Pivot.Srt} → {Γ : Pivot.Scope} →
      Pivot.Arm E G s Γ → Option (Pivot.Arm E G s Γ)) {G : Array Pivot.Iface} {s : Pivot.Srt} :
    {Γ : Pivot.Scope} → Pivot.Body E G s Γ → Option (Pivot.Body E G s Γ)
  | _, .bind v t rhs rest => (bodyOnArm f rest).map (.bind v t rhs ·)
  | _, .skip rest => (bodyOnArm f rest).map .skip
  | _, .exit x => (exitOnArm f x).map .exit

/-- `x` with its first arm `f` rewrites rewritten, at any depth. -/
meta partial def exitOnArm (f : {G : Array Pivot.Iface} → {s : Pivot.Srt} → {Γ : Pivot.Scope} →
      Pivot.Arm E G s Γ → Option (Pivot.Arm E G s Γ)) {G : Array Pivot.Iface} {s : Pivot.Srt} :
    {Γ : Pivot.Scope} → Pivot.Exit E G s Γ → Option (Pivot.Exit E G s Γ)
  | _, .jump a => (armOnArm f a).map .jump
  | _, .branch c t e => match armOnArm f t with
    | some t' => some (.branch c t' e)
    | none => (armOnArm f e).map (.branch c t ·)
  | _, .unreachable => none

/-- `a` rewritten by `f`, else the first arm of the block it nests that `f` rewrites. -/
meta partial def armOnArm (f : {G : Array Pivot.Iface} → {s : Pivot.Srt} → {Γ : Pivot.Scope} →
      Pivot.Arm E G s Γ → Option (Pivot.Arm E G s Γ)) {G : Array Pivot.Iface} {s : Pivot.Srt}
    {Γ : Pivot.Scope} (a : Pivot.Arm E G s Γ) : Option (Pivot.Arm E G s Γ) :=
  match f a with
  | some a' => some a'
  | none => match a with
    | .nest label formals args body => (bodyOnArm f body).map (.nest label formals args ·)
    | _ => none
end

/-- `p` with the first arm of its clauses' regions' entries `f` rewrites rewritten. -/
meta def onClauseArm (f : {G : Array Pivot.Iface} → {s : Pivot.Srt} → {Γ : Pivot.Scope} →
      Pivot.Arm E G s Γ → Option (Pivot.Arm E G s Γ)) : Pivot.Proc E → Option (Pivot.Proc E) :=
  onClause fun c => match c.region with
    | .mk g l entry => (bodyOnArm f entry).map fun e => { c with region := .mk g l e }

/-- The position of a slot of `Γ` other than `i` with the same sort that `ok` holds of, if there
is one. -/
meta def sameSortOther (Γ : Pivot.Scope) (i : Nat) (ok : Pivot.Slot → Bool := fun _ => true) :
    Option (Fin Γ.length) := Id.run do
  let some sl := Γ[i]? | return none
  for h : j in [:Γ.length] do
    if j != i && Γ[j].sort == sl.sort && ok Γ[j] then return some ⟨j, h.upper⟩
  return none

/-- The variable at the position `idx` of `Γ`, of the sort `s`, whatever the slot there is: a
pivot no type allows, for the match to refuse. -/
meta unsafe def varAtImpl {Γ : Pivot.Scope} {s : Pivot.Srt} (idx : Nat) : Option (Pivot.Var Γ s) :=
  some ⟨idx, unsafeCast ()⟩

@[implemented_by varAtImpl]
meta opaque varAt {Γ : Pivot.Scope} {s : Pivot.Srt} (_ : Nat) : Option (Pivot.Var Γ s) := none

/-- `x` at another type, as `castBody`. -/
meta unsafe def castAnyImpl {β γ : Type} (x : β) : Option γ := some (unsafeCast x)

@[implemented_by castAnyImpl]
meta opaque castAny {β γ : Type} (_ : β) : Option γ := none

/-- `c` read at the interface `I`: a clause no type allows, for the match to refuse. -/
meta def atIface {Ω : Pivot.Scope} (I : Pivot.Iface) (c : Pivot.PClause E Ω) : Option (Pivot.PClause E Ω) := do
  return { c with I, region := ← castAny c.region, args := ← castAny c.args, caps := ← castAny c.caps }

/-- `b` with its first exit `f` rewrites rewritten, not below its arms. -/
meta def bodyOnExit {G : Array Pivot.Iface} {s : Pivot.Srt}
    (f : {Γ : Pivot.Scope} → Pivot.Exit E G s Γ → Option (Pivot.Exit E G s Γ)) :
    {Γ : Pivot.Scope} → Pivot.Body E G s Γ → Option (Pivot.Body E G s Γ)
  | _, .bind v t rhs rest => (bodyOnExit f rest).map (.bind v t rhs ·)
  | _, .skip rest => (bodyOnExit f rest).map .skip
  | _, .exit x => (f x).map .exit

/-- `b` with one instruction more, or (`drop`) its last one less, before its exit. -/
meta def bodyAtEnd {G : Array Pivot.Iface} {s : Pivot.Srt} (drop : Bool) :
    {Γ : Pivot.Scope} → Pivot.Body E G s Γ → Option (Pivot.Body E G s Γ)
  | _, .bind v t rhs (.exit x) =>
    if drop then (castAny x).map .exit else (bodyAtEnd drop (.exit x)).map (.bind v t rhs ·)
  | _, .bind v t rhs rest => (bodyAtEnd drop rest).map (.bind v t rhs ·)
  | _, .skip rest => (bodyAtEnd drop rest).map .skip
  | _, .exit x => if drop then none else some (.bind ⟨1000⟩ .int (.lit (.int 0)) (castBody (.exit x)))

/-- `p` with the first instruction of its loop invariants' regions `f` rewrites rewritten. -/
meta def onHeadRhs (f : {Γ : Pivot.Scope} → Pivot.Rhs E Γ → Option (Pivot.Rhs E Γ)) :
    Pivot.Proc E → Option (Pivot.Proc E) :=
  onBlock fun b => (rewriteFirst (fun h => (regionOnRhs f h.region).map fun region => { h with region }) b.heads).map
    fun heads => { b with heads }

/-- A region's entry ending in a nested block, instead an edge to that block put in the graph. -/
meta partial def unnest : {Γ : Pivot.Scope} → Pivot.Body E #[] .bool Γ →
    Option ((I : Pivot.Iface) × Pivot.Graph E .bool #[I] × Pivot.Body E #[I] .bool Γ)
  | _, .bind v t rhs rest => (unnest rest).map fun ⟨I, g, b⟩ => ⟨I, g, .bind v t rhs b⟩
  | _, .exit (.jump (.nest l fs args body)) => do
    let I : Pivot.Iface := ⟨fs, []⟩
    let e : Pivot.Edge #[I] _ := { target := ⟨0, by simp⟩, args := ← castArgs args, caps := .nil }
    return ⟨I, .snoc .nil l I (castBody body), .exit (.jump (.go e))⟩
  | _, _ => none

/-! ## The mutants -/

/-- A mutant: what it changes, the refusal of the check it is named for, the module, and the change. -/
structure Mutant where
  what : String
  refusal : String
  text : String
  definable : List String := []
  change : Pivot.Program E → Option (Pivot.Program E)

meta def folded : List Mutant := [
  { what := "a procedure renamed", refusal := "another function", text := shapes
    change := onProc fun p => some { p with name := .str p.name "other" } },
  { what := "two blocks' labels permuted", refusal := "another branch", text := shapes
    change := onProc fun p =>
      if h : 3 ≤ p.n then
        let b₁ := p.blocks[1]; let b₂ := p.blocks[2]'(by omega)
        some { p with blocks := (p.blocks.set 1 { b₁ with label := b₂.label }).set 2 { b₂ with label := b₁.label } (by omega) }
      else none },
  { what := "a branch's arms swapped", refusal := "another branch", text := shapes
    change := onProc <| onBlock fun b => match b.term with
      | .branch c t f => some { b with term := .branch c f t }
      | _ => none },
  { what := "two clauses permuted", refusal := "another clause", text := shapes
    change := onProc fun p =>
      if h : 2 ≤ p.requires.size then some { p with requires := p.requires.swap 0 1 } else none },
  { what := "a clause made free", refusal := "another clause", text := shapes
    change := onProc fun p =>
      (rewriteFirst (fun c => if c.free then none else some { c with free := true }) p.requires).map
        fun requires => { p with requires } },
  { what := "a loop invariant moved", refusal := "a loop invariant elsewhere", text := heads
    change := onProc <| onBlock fun b =>
      (rewriteFirst (fun h => some { h with pos := h.pos + 1 }) b.heads).map fun heads => { b with heads } },
  { what := "two operands of one sort swapped", refusal := "another command", text := shapes
    change := onProc <| onCmd fun
      | .op pos dst name (sig := .values (n + 2)) o xs =>
        if xs[0] == xs[1] then none else some (.op pos dst name o (xs.swap 0 1))
      | _ => none },
  { what := "an operation replaced by another of its signature", refusal := "another command", text := shapes
    change := onProc <| onCmd fun
      | .op pos dst name (.prim .sub) xs => some (.op pos dst name (.prim .add) xs)
      | _ => none },
  { what := "a state read at another slot of its sort", refusal := "another state read", text := shapes
    change := onProc <| onClauseRhs fun {Γ} rhs => match rhs with
      | .read name x => (sameSortOther Γ x.val fun sl => sl.src matches .state ..).map (.read name ·)
      | _ => none },
  { what := "an assertion's kind changed", refusal := "another command", text := shapes
    change := onProc <| onCmd fun
      | .op pos dst name (.asserts .fault) xs => some (.op pos dst name (.asserts .property) xs)
      | _ => none },
  { what := "an assumption's justification changed", refusal := "another command", text := heads
    change := onProc <| onCmd fun
      | .op pos dst name (.assumes .downcast) xs => some (.op pos dst name (.assumes .fact) xs)
      | _ => none },
  { what := "a binder's mode flipped", refusal := "another binder", text := heads
    change := onProc <| onCmd fun
      | .quant pos dst name free index sort caps body actuals triggers =>
        some (.quant pos dst name (!free) index sort caps body actuals triggers)
      | _ => none },
  { what := "a bare fact forged as a restatement", refusal := "another assumption", text := shapes
    change := onProc <| onClauseRhs fun
      | .guard name .fact c => some (.guard name (.restated .fact) c)
      | _ => none },
  { what := "a clause's guard forged as an assumption", refusal := "another assumption", text := shapes
    change := onProc <| onClauseRhs fun
      | .guard name form c => some (.assume name form c)
      | _ => none },
  { what := "a command into another local of its sort", refusal := "another command", text := shapes
    change := onProc <| onCmd fun {Λ} c => match c with
      | .op pos dst name o site => (sameSortOther Λ dst.val).map fun d => .op pos d name o site
      | _ => none },
  { what := "a command repeated", refusal := "a block has other commands", text := shapes
    change := onProc <| onBlock fun b => b.cmds[0]?.map fun c => { b with cmds := #[c] ++ b.cmds } },
  { what := "a procedure twice", refusal := "internal: the pivot has other procedures", text := heads
    definable := ["first"]
    change := fun P => P.procs[0]?.map fun p => { P with procs := P.procs.push p } },
  { what := "a literal made a float", refusal := "another literal", text := heads
    change := onProc <| onCmd fun
      | .lit pos v (.int _) => some (.lit pos v (.float 1.5))
      | _ => none },
  { what := "a clause's comparison made a choice", refusal := "another operation", text := shapes
    change := onProc <| onClauseRhs fun
      | .op name (.prim .ge) _ => some (.op name (sig := .values 0) .chooses #v[])
      | _ => none },
  { what := "an operation's form at another result sort", refusal := "another command", text := shapes
    change := onProc <| onCmd fun
      | .op pos dst name (.prim .add) xs => some (.op pos dst name (.prim .lt) xs)
      | _ => none },
  { what := "a nested arm's formal named as a live value", refusal := "a block has another parameter"
    text := nests
    change := onProc <| onClauseArm fun {_ _ Γ} a => match a with
      | .nest label (sl :: rest) args body =>
        (Γ.find? fun live => live.sort == sl.sort && live.src matches .value _).bind fun live =>
          (castArgs args).map fun args => .nest label (live :: rest) args (castBody body)
      | _ => none }]

/-! ## What each mutant does -/

meta def grid (ty : Lambda.LMonoTy) : Option (List Input) :=
  match ty with
  | .tcons "int" [] => some [.int (-2), .int 0, .int 3, .int 12]
  | .tcons "bool" [] => some [.bool true, .bool false]
  | .tcons n [] =>
    if n.endsWith "Value" then some [.value (.integer 3), .value .exceptional] else none
  | _ => none

/-- Every combination of one element of each list. -/
meta def product {β : Type} : List (List β) → List (List β)
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (product rest).map (x :: ·)

/-- A run of Core's interpreter, as text. -/
meta def runText : Except String Convert.Exec.Result → String
  | .ok (.returned out _) => s!"returned {Std.format out}"
  | .ok (.assertionFailed l) => s!"failed {l}"
  | .ok (.blocked l) => s!"blocked at {l}"
  | .ok .exhausted => "exhausted"
  | .ok (.halted why) => s!"halted: {why}"
  | .error e => s!"not run: {e}"

/-- The runs of every procedure of `c` of a function of `q` on the grid of its own parameters,
each as `f(inputs): run`. -/
meta def runs (q : Pivot.Job E Info) (c : Converted Info) : List String :=
  q.m.funcs.toList.flatMap fun fn => Id.run do
    let some (.proc proc _) := c.program.decls.find? fun
        | .proc p _ => p.header.name.name == Convert.procedureName fn.name
        | _ => false
      | return []
    if fn.blocks.isEmpty then return []
    let own := proc.header.inputs.filter fun (x, _) => !c.state.any (·.ident == x.name)
    let some grids := own.mapM (grid ·.2) | return []
    return (product grids).map fun inputs =>
      let shown := ", ".intercalate (inputs.map fun i => toString (Std.format i.core))
      s!"{fn.name.escaped}({shown}): {runText (Convert.Exec.run c fn.name (inputs.map (·.core)))}"

/-- The line and the column, from 1, where `info`'s range starts in the module `text`. -/
meta def lineCol (text : String) (info : Info) : String :=
  let p := (Lean.FileMap.ofString text).toPosition info.range.start
  s!"{p.line}:{p.column + 1}"

/-- The statement table of `c`, of the module `text`, as text, each statement with the line and
column of its origin. -/
meta def table (text : String) (c : Converted Info) : List String :=
  c.statements.toList.map fun s =>
    let role := match s.role with
      | .asserts k => s!"asserts {k.word}"
      | .assumes w => s!"assumes {w.word}"
      | .marks => "marks"
      | .receipt w => s!"receipt {w.word}"
    s!"{s.procedure} {s.label} {role} at {lineCol text s.origin}"

/-- What folding the mutant `P'` instead of `P` changes: the first run on the grid with another
outcome, or the first statement of the table that differs, or nothing. -/
meta def moves (text : String) (q : Pivot.Job E Info) (C : Pivot.Checked E Info)
    (P P' : Pivot.Program E) : String :=
  match fold q C P, fold q C P' with
  | .ok c, .ok c' =>
    let r := runs q c; let r' := runs q c'
    match (r.zip r').find? (fun (a, b) => a != b) with
    | some (a, b) => s!"moves a run: {a}, mutant {(b.splitOn ": ").drop 1 |> ": ".intercalate}"
    | none =>
      let t := table text c; let t' := table text c'
      match ((t.zip t').find? fun (a, b) => a != b), t.length == t'.length with
      | some (a, b), _ => s!"moves a statement: {a}, mutant {b}"
      | none, false => s!"moves the table: {t.length} statements, mutant {t'.length}"
      | none, true => if toString c.program == toString c'.program then
          "the fold reads this from the module: the same program"
        else "moves the program only"
  | .ok _, .error e => s!"the fold refuses it: {e.reason}"
  | .error e, _ => s!"the original does not fold: {e}"

/-- What the match found, without the prefix every mismatch has. -/
meta def found (e : Convert.Error) : String :=
  let t := toString e.reason
  let pre := "internal: the pivot does not match the module: "
  if t.startsWith pre then (t.drop pre.length).toString else t

/-- The job, checks and pivot of the mutant `m`'s module, and the mutant, which the match refuses
with the message of its check; or fail. -/
meta def refuse (m : Mutant) :
    IO (Pivot.Job E Info × Pivot.Checked E Info × Pivot.Program E × Pivot.Program E) := do
  let (q, C, P) ← pivotOf m.text m.definable
  let some P' := m.change P | throw (.userError s!"{m.what}: the module has no place for it")
  match matchProgram q C P' with
  | .ok () => throw (.userError s!"{m.what}: the match accepts it")
  | .error e =>
    unless found e == m.refusal do throw (.userError s!"{m.what}: refused by another check ({found e})")
    return (q, C, P, P')

/--
info: the originals: shapes and heads match
-/
#guard_msgs in
#eval show IO Unit from do
  for (text, definable) in [(shapes, []), (heads, ["first"])] do
    let (q, C, P) ← pivotOf text definable
    unless matchProgram q C P matches .ok () do throw (.userError "an original is refused")
    unless fold q C P matches .ok _ do throw (.userError "an original does not fold")
  IO.println "the originals: shapes and heads match"

/--

info: another function: a procedure renamed; the fold refuses it: internal: the pivot names no function of the module
another branch: two blocks' labels permuted; moves a statement: .toy.f .toy.f!property@ensures.0^.lo#0: the count grows by a asserts property at 16:7, mutant .toy.f .toy.f!property@ensures.0^.hi#0: the count grows by a asserts property at 16:7
another branch: a branch's arms swapped; moves a run: .toy.f(0, 3): returned int.neg(3), mutant returned 3
another clause: two clauses permuted; moves a run: .toy.f(int.neg(2), 0): failed .toy.f!fault$.toy.f$@requires.0: a is not negative, mutant failed .toy.f!fault$.toy.f$@requires.1: b is not negative, and not above a hundred
another clause: a clause made free; moves a run: .toy.f(int.neg(2), int.neg(2)): failed .toy.f!fault$.toy.f$@requires.0: a is not negative, mutant blocked at .toy.f!fault$.toy.f$@requires.0: a is not negative
a loop invariant elsewhere: a loop invariant moved; moves a statement: .toy.count .toy.count!property.inv#0 asserts property at 12:7, mutant .toy.count .toy.count!property.inv#0 asserts property at 18:7
another command: two operands of one sort swapped; moves a run: .toy.f(0, 3): returned int.neg(3), mutant returned 3
another command: an operation replaced by another of its signature; moves a run: .toy.f(0, 3): returned int.neg(3), mutant returned 3
another state read: a state read at another slot of its sort; moves a run: .toy.f(3, 0): returned 3, mutant failed .toy.f!property@ensures.0^.hi#0: the count grows by a
another command: an assertion's kind changed; moves a run: .toy.f(12, 0): failed .toy.f!fault.k#0, mutant failed .toy.f!property.k#0
another command: an assumption's justification changed; moves a run: .toy.unboxed($dyn.ctor.core.exceptional): blocked at .toy.unboxed!downcast.d#0, mutant blocked at .toy.unboxed!fact.d#0
another binder: a binder's mode flipped; moves a run: .toy.free(int.neg(2)): returned true, mutant failed .toy.free!fault.all#0
another assumption: a bare fact forged as a restatement; moves a run: .toy.f(0, int.neg(2)): failed .toy.f!fault$.toy.f$@requires.1: b is not negative, and not above a hundred, mutant returned int.neg(2)
another assumption: a clause's guard forged as an assumption; the fold reads this from the module: the same program
another command: a command into another local of its sort; moves a run: .toy.f(int.neg(2), int.neg(2)): failed .toy.f!fault$.toy.f$@requires.0: a is not negative, mutant not run: the inputs do not type check: Procedure '.toy.f': [.toy.f]: a CFG-local shadows a procedure formal, output, or `old` binding.
a block has other commands: a command repeated; the fold refuses it: internal: a local is declared twice or at no ground type
internal: the pivot has other procedures: a procedure twice; moves a run: .toy.count(int.neg(2)): returned 1, mutant not run: the inputs do not type check: Error in procedure .toy.count: a declaration of this name already exists.
another literal: a literal made a float; the fold reads this from the module: the same program
another operation: a clause's comparison made a choice; the fold refuses it: .core.ge is not an expression, so a contract cannot apply it
another command: an operation's form at another result sort; moves a run: .toy.f(int.neg(2), int.neg(2)): failed .toy.f!fault$.toy.f$@requires.0: a is not negative, mutant not run: the inputs do not type check: Procedure '.toy.f': Impossible to unify int with bool.
a block has another parameter: a nested arm's formal named as a live value; the fold reads this from the module: the same program
-/
#guard_msgs in
#eval show IO Unit from do
  for m in folded do
    let (q, C, P, P') ← refuse m
    IO.println s!"{m.refusal}: {m.what}; {moves m.text q C P P'}"

/-- The mutants of the refusals the first ones do not reach. -/
meta def reached : List Mutant := [
  { what := "a clause dropped", refusal := "other clauses", text := shapes
    change := onProc fun p => if p.requires.isEmpty then none else some { p with requires := p.requires.pop } },
  { what := "an ensures clause entered at a parameter", refusal := "a clause entered with another operand"
    text := shapes
    change := onProc fun p => (rewriteFirst (fun c => do
      let x ← varAt (Γ := p.Ω) (s := .int) 0
      return { c with args := ← castArgs (Pivot.Args.cons x .nil) }) p.ensures).map fun ensures => { p with ensures } },
  { what := "a requires clause capturing the result", refusal := "a requires clause captures an old value or the result"
    text := shapes
    change := onProc <| onClause fun c => if c.I.caps.isEmpty then none else
      atIface ⟨c.I.formals, c.I.caps.map fun sl => { sl with src := .result }⟩ c },
  { what := "the clause scope reversed", refusal := "another clause scope", text := shapes
    change := onProc fun p => do
      return { p with Ω := p.Ω.reverse, requires := ← castAny p.requires, ensures := ← castAny p.ensures } },
  { what := "the locals reversed", refusal := "other locals", text := shapes
    change := onProc fun p => do return { p with Λ := p.Λ.reverse, blocks := ← castAny p.blocks } },
  { what := "the entry block labelled as the next", refusal := "a block has another label", text := shapes
    change := onProc fun p => if h : 2 ≤ p.n then
        some { p with blocks := p.blocks.set 0 { p.blocks[0] with label := (p.blocks[1]'(by omega)).label } (by omega) }
      else none },
  { what := "a jump to another block", refusal := "another jump", text := heads
    change := onProc <| onBlock fun {_ n} b => match b.term with
      | .goto t => some { b with term := .goto ⟨(t.val + 1) % n, Nat.mod_lt _ t.pos⟩ }
      | _ => none },
  { what := "a literal into a value of no local", refusal := "a literal of no local", text := heads
    change := onProc <| onCmd fun
      | .lit pos v c => some (.lit pos ⟨v.id + 1000⟩ c)
      | _ => none },
  { what := "a held literal made a tombstone", refusal := "a tombstone of a literal Core holds or reads", text := heads
    change := onProc <| onCmd fun
      | .lit pos _ _ => some (.skip pos)
      | _ => none },
  { what := "an operation made a tombstone", refusal := "a tombstone of no literal", text := shapes
    change := onProc <| onCmd fun
      | .op pos .. => some (.skip pos)
      | _ => none },
  { what := "a clause's region entered at another label", refusal := "a region has another entry", text := shapes
    change := onProc <| onClause fun c => match c.region with
      | .mk g l e => some { c with region := .mk g { name := .str l.name "other" } e } },
  { what := "a clause's instruction defining another value", refusal := "an instruction defines another value"
    text := shapes
    change := onProc <| onClause fun c => match c.region with
      | .mk g l (.bind v t rhs rest) => some { c with region := .mk g l (.bind ⟨v.id + 1000⟩ t rhs (castBody rest)) }
      | _ => none },
  { what := "an instruction more in a clause's block", refusal := "a block has more instructions", text := shapes
    change := onProc <| onClause fun c => match c.region with
      | .mk g l e => (bodyAtEnd false e).map fun e => { c with region := .mk g l e } },
  { what := "an instruction less in a clause's block", refusal := "a block has fewer instructions", text := shapes
    change := onProc <| onClause fun c => match c.region with
      | .mk g l e => (bodyAtEnd true e).map fun e => { c with region := .mk g l e } },
  { what := "a clause's literal read as an operation", refusal := "a literal for an operation", text := shapes
    change := onProc <| onClauseRhs fun
      | .lit _ => some (.op (nm ["x"]) (sig := .values 0) .chooses #v[])
      | _ => none },
  { what := "a state read at a slot of another sort", refusal := "a read at another sort", text := shapes
    change := onProc <| onClauseRhs fun {Γ} rhs => match rhs with
      | .read name x => ((List.finRange Γ.length).find? fun j => Γ[j].sort != Γ[x].sort).map (.read name ·)
      | _ => none },
  { what := "a cell read renamed", refusal := "another cell read", text := heads
    change := onProc <| onHeadRhs fun
      | .read name x => some (.read (.str name "other") x)
      | _ => none },
  { what := "an assertion's kind changed in a binder", refusal := "another assertion", text := heads
    change := onProc <| onCmd fun
      | .quant pos dst name free index sort caps body actuals triggers =>
        (regionOnRhs (fun
            | .check n .fault c => some (.check n .property c)
            | _ => none) body).map
          fun body => .quant pos dst name free index sort caps body actuals triggers
      | _ => none },
  { what := "a nested edge to another label", refusal := "another nested edge", text := nests
    change := onProc <| onClauseArm fun a => match a with
      | .nest l fs args body => some (.nest { name := .str l.name "other" } fs args body)
      | _ => none },
  { what := "a nested block's parameter dropped", refusal := "a block has other parameters", text := nests
    change := onProc <| onClauseArm fun a => match a with
      | .nest l (_ :: fs) args body => (castArgs args).map fun args => .nest l fs args (castBody body)
      | _ => none },
  { what := "an ensures clause capturing its parameter", refusal := "a block's parameter is one of its captures"
    text := shapes
    change := onProc fun p => (rewriteFirst (fun c => atIface ⟨c.I.formals, c.I.caps ++ c.I.formals⟩ c)
      p.ensures).map fun ensures => { p with ensures } },
  { what := "a binder capturing a value it does not read", refusal := "a region captures a value it does not read"
    text := heads
    change := onProc <| onCmd fun
      | .quant pos dst name free index sort caps body actuals triggers => do
        let caps := caps ++ [⟨.value ⟨1000⟩, .int⟩]
        return .quant pos dst name free index sort caps (← castAny body) (← castAny actuals) triggers
      | _ => none },
  { what := "a branch on another condition", refusal := "another branch condition", text := joins
    change := onProc <| onClause fun c => match c.region with
      | .mk g l e => (bodyOnExit (fun x => match x with
          | .branch _ yes no => (varAt 1).map fun c' => .branch c' yes no
          | _ => none) e).map fun e => { c with region := .mk g l e } },
  { what := "a join's label renamed", refusal := "another edge", text := joins
    change := onProc <| onClause fun c => match c.region with
      | .mk (.snoc rest jl I body) l e =>
        some { c with region := .mk (.snoc rest { name := .str jl.name "other" } I body) l e }
      | _ => none },
  { what := "a join nested where two edges enter it", refusal := "a nested block more than one edge enters"
    text := joins
    change := onProc <| onClause fun c => match c.region with
      | .mk (.snoc rest jl I jbody) l e =>
        (bodyOnArm (fun a => match a with
          | .go eg => do return .nest jl I.formals (← castArgs eg.args) (← castAny jbody)
          | _ => none) e).map fun e => { c with region := .mk (.snoc rest jl I jbody) l e }
      | _ => none },
  { what := "a nested block put in the graph", refusal := "a block one edge enters is in the graph", text := nests
    change := onProc <| onClause fun c => match c.region with
      | .mk .nil l e => (unnest e).map fun ⟨_, g, e⟩ => { c with region := .mk g l e }
      | _ => none },
  { what := "a binder's trigger dropped", refusal := "other triggers", text := joins
    change := onProc <| onCmd fun
      | .quant pos dst name free index sort caps body actuals _ => some (.quant pos dst name free index sort caps body actuals .nil)
      | _ => none }]

/--
info: other clauses: a clause dropped
a clause entered with another operand: an ensures clause entered at a parameter
a requires clause captures an old value or the result: a requires clause capturing the result
another clause scope: the clause scope reversed
other locals: the locals reversed
a block has another label: the entry block labelled as the next
another jump: a jump to another block
a literal of no local: a literal into a value of no local
a tombstone of a literal Core holds or reads: a held literal made a tombstone
a tombstone of no literal: an operation made a tombstone
a region has another entry: a clause's region entered at another label
an instruction defines another value: a clause's instruction defining another value
a block has more instructions: an instruction more in a clause's block
a block has fewer instructions: an instruction less in a clause's block
a literal for an operation: a clause's literal read as an operation
a read at another sort: a state read at a slot of another sort
another cell read: a cell read renamed
another assertion: an assertion's kind changed in a binder
another nested edge: a nested edge to another label
a block has other parameters: a nested block's parameter dropped
a block's parameter is one of its captures: an ensures clause capturing its parameter
a region captures a value it does not read: a binder capturing a value it does not read
another branch condition: a branch on another condition
another edge: a join's label renamed
a nested block more than one edge enters: a join nested where two edges enter it
a block one edge enters is in the graph: a nested block put in the graph
other triggers: a binder's trigger dropped
-/
#guard_msgs in
#eval show IO Unit from do
  for m in reached do
    discard <| refuse m
    IO.println s!"{m.refusal}: {m.what}"

/-- A call through a code literal, which the pivot holds as a tombstone (`Cmd.skip`): no Core value
is bound to it. -/
meta def codeLiteral := "module toy {
  func @toy.callee(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      ret(%x.0)
  }
  func @toy.caller(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %g.0 : base.Fn([base.Int], base.Int) = const @toy.callee
      %r.0 : base.Int = base.callCode[[base.Int], base.Int](%g.0, %x.0)
      ret(%r.0)
  }
}"

/-- info: a code literal held: a code literal held as a literal -/
#guard_msgs in
#eval show IO Unit from do
  let (q, C, P) ← pivotOf codeLiteral
  let some caller := q.m.funcs.find? (·.name == nm ["toy", "caller"]) | throw (.userError "no caller")
  let some ins := caller.blocks[0]?.bind (·.instrs[0]?) | throw (.userError "no instruction")
  let some c := (match ins with | .const _ _ c => some c | _ => none) | throw (.userError "no code literal")
  let v := ins.result.id
  let forge : {Λ : Pivot.Scope} → Pivot.Cmd E Λ → Option (Pivot.Cmd E Λ)
    | _, .skip pos => some (.lit pos v c)
    | _, _ => none
  let some P' := onProc (fun p => if p.name == caller.name then onCmd forge p else none) P
    | throw (.userError "the code literal is no tombstone")
  match matchProgram q C P' with
  | .ok () => throw (.userError "the match accepts a code literal held as a literal")
  | .error e => IO.println s!"{found e}: a code literal held as a literal"

/-- info: defs: no definition: refused (internal: the pivot has other definitions)
defs: a definition twice: refused (internal: the pivot has other definitions) -/
#guard_msgs in
#eval show IO Unit from do
  let (q, C, P) ← pivotOf heads ["first"]
  unless P.defs.size == 1 do throw (.userError "no one definition")
  for (what, defs) in [("no definition", #[]), ("a definition twice", P.defs ++ P.defs)] do
    match matchProgram q C { P with defs } with
    | .ok () => throw (.userError s!"the match accepts {what}")
    | .error e => IO.println s!"defs: {what}: refused ({found e})"

/-- A `requires` clause that checks a parameter, then assumes it again, then returns it: the
assumption restates the check. -/
meta def restating := "module toy {
  func @toy.r(%c.0 : base.Bool) -> base.Int
    requires {
      pre.0():
        %x.0 : base.Unit = core.assertFault(%c.0)
        %y.0 : base.Unit = core.assumeFact(%c.0)
        ret(%c.0)
    } {
    entry.0(%c.0 : base.Bool):
      ret(0)
  }
}"

/-- `restating`'s clause with its one capture listed twice, its check reading the first copy, its
restated assumption the copy at `assumed` once the check's result is bound (`1` the first, `2`
the second), and its value the first: the same raw conditions, other positions. -/
meta def twiceCaptured (assumed : Nat) {Ω : Pivot.Scope} : Pivot.PClause E Ω → Option (Pivot.PClause E Ω)
  | { free, message, I := ⟨[], [sl]⟩, region := .mk .nil label
        (.bind vx tx (.check nx kx _) (.bind vy ty (.guard ny form _) (.exit (.jump (.ret _))))),
      caps := .cons cap .nil, .. } => do
    let c₀ ← varAt 0
    let c₁ ← varAt assumed
    let c₂ ← varAt 2
    let I' : Pivot.Iface := ⟨[], [sl, sl]⟩
    let entry : Pivot.Body E #[] .bool I'.scope :=
      .bind vx tx (.check nx kx c₀) (.bind vy ty (.guard ny form c₁) (.exit (.jump (.ret c₂))))
    return { free, message, I := I', region := .mk .nil label entry, args := .nil,
             caps := .cons cap (.cons cap .nil) }
  | _ => none

/--
info: a capture listed twice, the assumption reading the check's copy: accepted
a capture listed twice, the assumption reading the other copy: refused (a restated assumption of no check before it)
-/
#guard_msgs in
#eval show IO Unit from do
  let (q, C, P) ← pivotOf restating
  for (assumed, which) in [(1, "the check's copy"), (2, "the other copy")] do
    let change (p : Pivot.Proc E) : Option (Pivot.Proc E) :=
      (rewriteFirst (twiceCaptured assumed) p.requires).map fun requires => { p with requires }
    let some P' := onProc change P | throw (.userError "the clause is not of the shape forged")
    let what := s!"a capture listed twice, the assumption reading {which}"
    match matchProgram q C P' with
    | .ok () => IO.println s!"{what}: accepted"
    | .error e => IO.println s!"{what}: refused ({found e})"

/-- A function whose block `r` reads the value its sibling arm `l` defines: in its body, or (`clause`)
in its `requires` clause. -/
meta def sibling (clause : Bool) : String :=
  let arms (pad : String) := s!"{pad}%c.0 : base.Bool = core.lt(%a.0, 0)
{pad}branch(%c.0) ^l.0() ^r.0()
{pad.drop 2}l.0():
{pad}%x.0 : base.Int = core.add(%a.0, 1)
{pad}%p.0 : base.Bool = core.ge(%x.0, 0)
{pad}ret({if clause then "%p.0" else "%x.0"})
{pad.drop 2}r.0():
{pad}%y.0 : base.Int = core.add(%x.0, 1)
{pad}%q.0 : base.Bool = core.ge(%y.0, 0)
{pad}ret({if clause then "%q.0" else "%y.0"})
"
  if clause then s!"module toy \{
  func @toy.f(%a.0 : base.Int) -> base.Int
    requires \{
      pre.0():
{arms "        "}    } \{
    entry.0(%a.0 : base.Int):
      ret(%a.0)
  }
}"
  else s!"module toy \{
  func @toy.f(%a.0 : base.Int) -> base.Int \{
    entry.0(%a.0 : base.Int):
{arms "      "}  }
}"

/--
info: a body's read of its sibling arm's value: not read, toy.dyn:2:2: @toy.f is not well formed
  `%x.0` (defined in `l.0`) is used in `r.0`, reachable via `entry.0 → r.0` without it
a clause's read of its sibling arm's value: not read, toy.dyn:2:2: @toy.f is not well formed
  in a requires clause, `%x.0` (defined in `l.0`) is used in `r.0`, reachable via `pre.0 → r.0` without it
-/
#guard_msgs in
#eval show IO Unit from do
  for (clause, what) in [(false, "a body"), (true, "a clause")] do
    match ← read (sibling clause) with
    | .ok _ => throw (.userError s!"{what}'s read of its sibling arm's value reads")
    | .error e => IO.println s!"{what}'s read of its sibling arm's value: not read, {e}"

/-- A function whose two arms define a value of one name. -/
meta def twiceNamed := "module toy {
  func @toy.f(%x.0 : base.Int) -> base.Int {
    entry.0(%x.0 : base.Int):
      %c.0 : base.Bool = core.lt(%x.0, 0)
      branch(%c.0) ^a.0() ^b.0()
    a.0():
      %z.0 : base.Int = core.add(%x.0, 1)
      ret(%z.0)
    b.0():
      %z.0 : base.Int = core.add(%x.0, 2)
      ret(%z.0)
  }
}"

/-- info: a value name defined twice: not read, toy.dyn:10:6: %z.0 is defined twice -/
#guard_msgs in
#eval show IO Unit from do
  match ← read twiceNamed with
  | .ok _ => throw (.userError "a value name defined twice reads")
  | .error e => IO.println s!"a value name defined twice: not read, {e}"

/-- A binder's region whose second block takes the function's cell, or (`twin`) the value read
from it. -/
meta def cellParam (twin : Bool) : String :=
  let (pass, param, readCell) := if twin then
      ("          %v.0 : base.Int = base.refGet[base.Int](%c.0)\n          jump ^r.0(%v.0)",
       "%d.0 : base.Int", "")
    else ("          jump ^r.0(%c.0)", "%d.0 : base.Ref(base.Int)",
      "          %v.1 : base.Int = base.refGet[base.Int](%d.0)\n")
  s!"module toy \{
  func @toy.f(%x.0 : base.Int) -> base.Bool \{
    entry.0(%x.0 : base.Int):
      %c.0 : base.Ref(base.Int) = base.refNew[base.Int](%x.0)
      %q.0 : base.Bool = core.forallInt \{
        q.0(%j.0 : base.Int):
{pass}
        r.0({param}):
{readCell}          %ok.0 : base.Bool = core.ge({if twin then "%d.0" else "%v.1"}, %j.0)
          ret(%ok.0)
      }
      ret(%q.0)
  }
}"

/--
info: a block's parameter that is a cell: .toy.f: %.d#0 has a type that holds a cell or a code pointer, which has no Core value
its twin, the value read from the cell: converted
-/
#guard_msgs in
#eval show IO Unit from do
  for (twin, what) in [(false, "a block's parameter that is a cell"),
      (true, "its twin, the value read from the cell")] do
    let .ok m ← read (cellParam twin) | throw (.userError s!"{what}: does not read")
    match toCore m with
    | .ok _ => IO.println s!"{what}: converted"
    | .error e => IO.println s!"{what}: {e}"

end Strata.Dyn.PivotMatchedTest
