/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public meta import Lean.Elab.Command
public meta import Lean.Elab.Eval
public meta import StrataDyn.DSL.Elab
public meta import StrataDyn.Exec.Rules
public meta import StrataDyn.Exec.Table
public meta import StrataDyn.Exec.Types
public meta import StrataDyn.Exec.World
public meta import StrataDyn.Core.Policy
public meta import StrataDyn.Core.Admit
public meta import StrataDyn.Core.Heap
public meta import StrataDyn.Core.Vocab
public meta import StrataDyn.Base
public import StrataDyn.Core.Policy
import all StrataDyn.Core.Policy
public import StrataDyn.Core.Admit
public import StrataDyn.Core.Heap
public import StrataDyn.Core.Vocab

set_option autoImplicit false

/-!
# `#dyn_core_env`: the Core-shaped environment of a source environment

The Core-shaped target of a source environment `E`, `coreEnvOf E`, as a compile-time
generator:

```lean
#dyn_core_env CoreRes for Res (policy := resPolicy)
```

reads the record `environment Res` left, the policy (`StrataDyn/Core/Policy.lean`, a value the
command evaluates), and declares `environment CoreRes extends Core.Vocab` holding, under the
policy's namespace:

* a representation datatype for each source primitive the policy maps to one, as the policy
  spells it out; a primitive the policy represents by a Core primitive adds nothing, and the
  Core primitive takes the source primitive's parameters, of the same kinds; a primitive the
  policy says nothing about is an error;
* an image datatype per source datatype beyond the base, with the same constructors, their
  fields' types mapped (source primitives through the policy, source datatypes to their images,
  the base's types kept); a datatype with parameters or in a `mutual` group is refused (below);
* per constructor of each of these datatypes, a tester `isC (v : T) : Bool` and, per field `f`,
  a guarded selector `getC_f (v : T) : ⟦f⟧`, whose rule faults (`Fault.failure`) on another
  constructor;
* per datatype `T` of these that has a constructor without fields, an initial value
  `initialT : T` (`Core.Policy.initialName`), whose rule is the first such
  constructor.  Demotion does not use it: a cell's default is a placeholder, the constructor
  itself (`Core.placeholders`).  A datatype without such a constructor has none;
* per object type of the policy (`Core.Policy.objects`), the datatype of its references and its
  heap instructions; per state variable (`Core.Policy.stateVars`), its read and its write; and
  the constant map of each key type (`Core.Policy.mapKeys`): `StrataDyn/Core/Heap.lean`.

Then it runs `#dyn_types CoreRes`, emits the testers' and selectors' rules in `CoreResRules`,
and, when the policy declares state, the world `CoreResRules.World`, a structure with one field
per object type and per state variable holding its part (`StrataDyn/Core/Heap.lean`), a
`HasPart` instance for each, and the rules of the heap instructions and of the state
variables' reads and writes; checks `#dyn_coverage CoreRes (complete)` and builds `#dyn_sem_table CoreResSem for
CoreRes` at that world (or at the default `Unit` without state), so
the result is executable, and a module over it runs on Dyn's engine.  The handle is
`CoreRes.env`, with `Base ≼ CoreRes.env` by construction; `Core.CoreShaped CoreRes.env` holds,
since nothing added returns a value and has successors.  The policy goes with it, as the
instance `Core.Target CoreRes.env` (named `CoreRes.env.target`), which the conversion to Core
reads.  Visibility follows the scope, as a `def`'s does.

It refuses a target the conversion to Core does not cover by the admission (`Core.Ref.admit`),
which it runs on the environment it declared, before the target's instance: a mutual group of
datatypes, a datatype with parameters, a field that names its own datatype, a field or a state
variable that holds a reference or a closure, an object's field without an initial value, and
the admission's other checks.  A target refused, or one a later step fails to make, is undone,
so it leaves no declaration.  Before generating, it refuses only what no environment could
declare: a field that names a datatype declared after its group (`checkDeclaredBefore`), and a
name the policy would declare twice (`checkThreaded`): two state variables of one name, and a
datatype of the policy's name, or an object's reference type, that the target declares otherwise
as well.  The policy's datatypes are named apart from the base's and the vocabulary's types too.

The policy's term is evaluated at elaboration time, so what it names from another module needs
that module `meta import`ed; the policy type itself comes with this one.
-/

public meta section

namespace Strata.Dyn.Core

open Lean Elab Command
open Strata.Dyn.DSL hiding Name Kind
open Strata.Dyn.Exec (resolveEnv findTypeRule? typesOf lastString fieldTerm GenCtx execId heads
  showEnvName needsToken)

set_option hygiene false

/-! ## Reading the source -/

/-- A datatype the target declares: its Lean name, environment name and parameters, and its
constructors, each with its fields' types over the target's names and the datatype's parameters.
A constructor's two names differ when the source wrote `as`. -/
structure Data where
  lean : String
  envName : Lean.Name
  params : Array (String × Bool × Strata.Dyn.Kind)
  ctors : Array (String × String × Array (String × DSL.Ty))
  /-- Which source declaration it comes from, for the docstring. -/
  origin : String

/-- A group of datatypes declared together. -/
abbrev Group := Array Data

/-- What generating one target reads: the policy, the names the target's ancestry declares, and
the source's types. -/
structure Ctx where
  policy : Policy
  /-- The types `Vocab` and its ancestors declare, by environment name: kept as they are. -/
  kept : Std.HashMap Lean.Name TypeInfo
  /-- The source's types and its ancestors', by environment name. -/
  types : Std.HashMap Lean.Name TypeInfo

/-- The target type the source type `h` maps to, applied to nothing (`Policy.headOf`, which
the policy's table shares): itself if the vocabulary declares it, its image if it is a source
datatype, else its representation under the policy. -/
def Ctx.head (cx : Ctx) (h : Lean.Name) : CommandElabM Strata.Dyn.Name := do
  unless cx.kept.contains h || cx.types.contains h do throwError "unknown source type {showName h}"
  let isData (n : Strata.Dyn.Name) : Bool := (cx.types[leanName n]?).any (·.isData)
  match cx.policy.headOf (cx.kept.contains ∘ leanName) isData (dynName h) with
  | some n => return n
  | none => throwError "the policy does not say how `{showName h}` is represented; \
      add it to `primitives`"

/-- `t` with every source head mapped; a primitive represented by a datatype takes no arguments. -/
partial def Ctx.mapTy (cx : Ctx) : DSL.Ty → CommandElabM DSL.Ty
  | .var i => pure (.var i)
  | .list es => .list <$> es.mapM cx.mapTy
  | .app h args => do
    let h' ← cx.head (leanName h)
    if !args.isEmpty then
      if let some (.datatype d) := cx.policy.representation? h then
        throwError "`{showEnvName (leanName h)}` takes arguments, so `{d.name}` cannot represent it"
    return .app h' (← args.mapM cx.mapTy)

/-- The datatype groups of the source beyond the base, in declaration order, each member's
fields mapped.  A group is read off the record: a `data` stage lists its members' constructors,
then their case instructions, so consecutive case instructions name one group. -/
def sourceGroups (cx : Ctx) (src : EnvEntry) : CommandElabM (Array Group) := do
  let mut groups : Array Group := #[]
  for e in (ancestry (← getEnv) src.leanNs).reverse do
    let mut members : Array Lean.Name := #[]
    let flush (members : Array Lean.Name) (groups : Array Group) : CommandElabM (Array Group) := do
      if members.isEmpty then return groups
      let mut g : Group := #[]
      for d in members do
        if cx.kept.contains d then continue
        let some t := e.types.find? (·.envName == d) | throwError "no record of {showName d}"
        let ctors := (e.ops.filterMap fun o => match o.kind with
          | .ctor d' j => if d' == d then some (j, o) else none
          | _ => none).qsort (·.1 < ·.1) |>.map (·.2)
        let cs ← ctors.mapM fun c => do
          let fields ← c.args.mapM fun (x, ty) => return (x, ← cx.mapTy ty)
          return (lastString c.lean, lastString c.envName, fields)
        g := g.push { lean := lastString t.lean, envName := leanName (cx.policy.imageName (dynName d)),
                      params := t.params, ctors := cs, origin := showName d }
      return if g.isEmpty then groups else groups.push g
    for o in e.ops do
      match o.kind with
      | .case d => members := members.push d
      | _ =>
        groups ← flush members groups
        members := #[]
    groups ← flush members groups
  return groups

/-- The policy's datatypes, one group each: the reference type of each object type, which
the others may name, then the representation datatypes, in the policy's order. -/
def policyGroups (cx : Ctx) : Array Group :=
  let group (d : Policy.Datatype) (origin : String) : Group := #[{
    lean := d.name, envName := leanName (cx.policy.targetName d.name), params := #[]
    ctors := d.ctors.map fun c => (c.name, c.name, c.fields.map fun f => (f.name, f.type))
    origin }]
  (cx.policy.objects.map fun o => group o.datatype s!"a reference to a {o.name}") ++
    cx.policy.primitives.filterMap fun (src, r) =>
      match r with
      | .primitive _ => none
      | .datatype d => some (group d (showEnvName (leanName src)))

/-- **Refuse a field that names a datatype declared after its group**, at `ref`, before anything is
generated: the target declares the policy's datatypes before the source's images, each group
before the next, and the DSL declares a datatype before its uses, so no environment would be
made.  `before` holds the datatypes declared earlier, `all` every datatype the target declares.
What else a target's datatypes may not have, the admission refuses (`Core.Ref.admit`). -/
def checkDeclaredBefore (ref : Syntax) (all : Std.HashSet Lean.Name)
    (before : Std.HashSet Lean.Name) (g : Group) : CommandElabM (Std.HashSet Lean.Name) := do
  let declared := g.foldl (fun acc d => acc.insert d.envName) before
  for d in g do
    for (_, c, fields) in d.ctors do
      for (f, ty) in fields do
        if let some h := (heads ty).find? fun h => all.contains h && !declared.contains h then
          throwErrorAt ref "the field `{f}` of `{c}` in `{showEnvName d.envName}` is of \
            `{showTy #[] ty}`, which names `{showEnvName h}`, declared after it: a target \
            declares a datatype before its uses"
  return declared

/-- **Refuse a policy that would declare a name twice**, at the policy, before anything is
generated: two state variables of one name, or a datatype of the policy's name or of an object's
reference type that the target declares otherwise as well.  The DSL would refuse the second
declaration anyway, so no environment would be made; these give the reason.  `groups` are the
datatypes the target is about to declare.  What else a policy's heap may not be, the admission
refuses (`Core.Ref.admit`). -/
def checkThreaded (ref : Syntax) (p : Policy) (groups : Array Group) :
    CommandElabM Unit := do
  let mut seen : Std.HashSet String := {}
  for g in p.stateVars do
    if seen.contains g.name then
      throwErrorAt ref "two of the target's state variables are named `{g.name}`: the \
        allocation counter, the fields' maps and the globals each need a name of their own"
    seen := seen.insert g.name
  -- The datatypes the target declares of a name, with their constructors and fields.
  let shapes (n : Lean.Name) : List (List (String × List (String × DSL.Ty))) :=
    (groups.flatMap id).toList.filterMap fun d =>
      if d.envName == n then some (d.ctors.toList.map fun (_, c, fs) => (c, fs.toList)) else none
  let ctorsText (shape : List (String × List (String × DSL.Ty))) : String :=
    ", ".intercalate (shape.map fun c => s!"`{c.1}`")
  for o in p.objects do
    let n := leanName (p.targetName o.name)
    let own := (o.datatype.ctors.toList.map fun c =>
      (c.name, c.fields.toList.map fun f => (f.name, f.type)))
    if let some other := (shapes n).find? (· != own) then
      throwErrorAt ref "`{showEnvName n}`, the reference type of the object `{o.name}`, is also \
        the datatype of the constructors {ctorsText other}: an object's reference type is its own, \
        of the one constructor `{showEnvName (leanName (o.refCtor p))}` holding the address"
  for (src, r) in p.primitives do
    let .datatype dt := r | continue
    let n := leanName (p.targetName dt.name)
    let own := dt.ctors.toList.map fun c => (c.name, c.fields.toList.map fun f => (f.name, f.type))
    if let some other := (shapes n).find? (· != own) then
      throwErrorAt ref "`{showEnvName n}`, the representation of `{showEnvName (leanName src)}`, \
        is also the datatype of the constructors {ctorsText other}: the policy's datatype is the \
        target's datatype of its name"

/-! ## Writing the block -/

/-- `t` as a block writes it, with variable `i` named `vars[i]`.  Every head is written in full,
which resolves in any namespace of the block. -/
partial def tyStx (vars : Array String) : DSL.Ty → CommandElabM (TSyntax `dynTy)
  | .var i => do
    let some x := vars[i]? | throwError "type parameter {i} is out of range"
    `(dynTy| $(mkIdent (Lean.Name.mkSimple x)):ident)
  | .list es => do
    let elems ← es.mapM fun
      | .var j => do
        let some x := vars[j]? | throwError "type parameter {j} is out of range"
        `(dynTy| *$(mkIdent (Lean.Name.mkSimple x)):ident)
      | e => tyStx vars e
    `(dynTy| [$elems,*])
  | .app h args => do
    let id := mkIdent (leanName h)
    if args.isEmpty then `(dynTy| $id:ident)
    else
      let args ← args.mapM fun a => do
        let s ← tyStx vars a
        match a with
        | .app _ as => if as.isEmpty then pure s else `(dynTy| ($s))
        | _ => pure s
      `(dynTy| $id:ident $args*)

/-- The parameters of a `data` declaration. -/
def tyParams (ps : Array (String × Bool × Strata.Dyn.Kind)) : CommandElabM (Array (TSyntax ``DSL.dynTyParam)) :=
  ps.mapM fun (x, pos, k) => do
    let id := mkIdent (Lean.Name.mkSimple x)
    match pos, k with
    | true, .type => `(dynTyParam| (+$id))
    | false, .type => `(dynTyParam| ($id))
    | true, .list => `(dynTyParam| (+$id : list))
    | false, .list => `(dynTyParam| ($id : list))

/-- An instruction's type parameters, `[a (cs : list)]`, or nothing. -/
def insnParams (ps : Array (String × Bool × Strata.Dyn.Kind)) :
    CommandElabM (Option (TSyntax ``DSL.dynInsnParams)) := do
  if ps.isEmpty then return none
  let items ← ps.mapM fun (x, _, k) => do
    let id := mkIdent (Lean.Name.mkSimple x)
    match k with
    | .type => pure id.raw
    | .list => return (← `(dynListParams| ($id : list))).raw
  return some ⟨mkNode ``DSL.dynInsnParams #[mkAtom "[", mkNullNode items, mkAtom "]"]⟩

/-- `as "s"` when the environment name differs from the Lean name. -/
def asClause (lean env : String) : CommandElabM (Option (TSyntax ``DSL.dynAs)) :=
  if lean == env then pure none else some <$> `(dynAs| as $(Syntax.mkStrLit env))

/-- The `data` declaration of `d`. -/
def dataDecl (d : Data) : CommandElabM (TSyntax `dynDecl) := do
  let vars := d.params.map (·.1)
  let ctors ← d.ctors.mapM fun (lean, env, fields) => do
    let bs ← fields.mapM fun (x, ty) => do
      let t ← tyStx vars ty
      `(dynBinder| ($(mkIdent (Lean.Name.mkSimple x)):ident : $t))
    let id := mkIdent (Lean.Name.mkSimple lean)
    let as? ← asClause lean env
    `(dynCtor| | $id:ident $[$as?:dynAs]? $bs:dynBinder*)
  let doc? := some (mkDoc s!"The Core representation of `{d.origin}`, generated by `#dyn_core_env`.")
  let id := mkIdent (Lean.Name.mkSimple d.lean)
  let ps ← tyParams d.params
  let as? ← asClause d.lean (lastString d.envName)
  `(dynDecl| $[$doc?:docComment]? data $id:ident $[$as?:dynAs]? $ps:dynTyParam* where $ctors:dynCtor*)

/-- The testers and guarded selectors of `d`'s constructors, and `d`'s initial value if a
constructor of it takes no fields. -/
def accessorDecls (cx : Ctx) (d : Data) : CommandElabM (Array (TSyntax `dynDecl)) := do
  let vars := d.params.map (·.1)
  let self : DSL.Ty := .app (dynName d.envName) (TypeExpr.Raw.vars (d.params.map (·.2.2)))
  let selfStx ← tyStx vars self
  let tps? ← insnParams d.params
  let boolStx ← tyStx vars (.app Base.Bool.name #[])
  let mut out := #[]
  for (_, env, fields) in d.ctors do
    let ctor := showName (leanName (cx.policy.targetName env))
    let tester := mkIdent (Lean.Name.mkSimple (Policy.lastComponent (cx.policy.testerName env)))
    let doc? := some (mkDoc s!"Whether `v` is `{ctor}`.")
    out := out.push (← `(dynDecl| $[$doc?:docComment]? pure insn $tester:ident
      $[$tps?:dynInsnParams]? (v : $selfStx) : $boolStx))
    for (f, ty) in fields do
      let id := mkIdent (Lean.Name.mkSimple (Policy.lastComponent (cx.policy.selectorName env f)))
      let doc? := some (mkDoc
        s!"The field `{f}` of `v`, which must be `{ctor}`: a fault otherwise.")
      out := out.push (← `(dynDecl| $[$doc?:docComment]? pure insn $id:ident
        $[$tps?:dynInsnParams]? (v : $selfStx) : $(← tyStx vars ty)))
  if d.ctors.any (·.2.2.isEmpty) then
    let id := mkIdent (Lean.Name.mkSimple
      (Policy.lastComponent (cx.policy.initialName (lastString d.envName))))
    let doc? := some (mkDoc s!"An initial value of `{showName d.envName}`: what a cell holds \
      before its first write.")
    out := out.push (← `(dynDecl| $[$doc?:docComment]? pure insn $id:ident
      $[$tps?:dynInsnParams]? : $selfStx))
  return out

/-- An instruction of the heap without type parameters, `writes` or `reads`. -/
def heapInsn (writes : Bool) (doc : String) (name : Strata.Dyn.Name)
    (operands : Array (String × DSL.Ty)) (result : DSL.Ty) : CommandElabM (TSyntax `dynDecl) := do
  let id := mkIdent (Lean.Name.mkSimple (Policy.lastComponent name))
  let bs ← operands.mapM fun (x, t) => do
    `(dynBinder| ($(mkIdent (Lean.Name.mkSimple x)):ident : $(← tyStx #[] t)))
  let ret ← tyStx #[] result
  let doc? := some (mkDoc doc)
  if writes then `(dynDecl| $[$doc?:docComment]? writes insn $id:ident $bs:dynBinder* : $ret)
  else `(dynDecl| $[$doc?:docComment]? reads insn $id:ident $bs:dynBinder* : $ret)

/-- The heap instructions of each object type, the read and the write of each state variable,
and the constant map of each key type.  Each declares the effect its rule has: a new object, a
field's write and a state variable's write `writes`, their reads `reads`, and a constant map, as
the testers, the guarded selectors and the initial values (`accessorDecls`) and the datatypes'
constructors and case instructions, `pure`.  So every generated operation declares its rule's
effect by construction, and no check of it can fail. -/
def heapDecls (cx : Ctx) : CommandElabM (Array (TSyntax `dynDecl)) := do
  let p := cx.policy
  let unit : DSL.Ty := .app Base.Unit.name #[]
  let objects ← p.objects.flatMapM fun o => o.ops.mapM fun op =>
    let ref := o.refType p
    match op with
    | .new => heapInsn true s!"A new `{o.name}`, its fields at their types' initial values."
        (p.heapOpName o op) #[] ref
    | .get f => heapInsn false s!"The field `{f.name}` of the `{o.name}` at `ref`."
        (p.heapOpName o op) #[("ref", ref)] f.type
    | .set f => heapInsn true s!"Write the field `{f.name}` of the `{o.name}` at `ref`."
        (p.heapOpName o op) #[("ref", ref), ("value", f.type)] unit
  let vars ← p.stateVars.flatMapM fun g => return #[
    ← heapInsn false s!"The state variable `{g.name}`." (p.varGetName g) #[] g.type,
    ← heapInsn true s!"Write the state variable `{g.name}`." (p.varSetName g)
        #[("value", g.type)] unit]
  let consts ← p.mapKeys.mapM fun k => do
    let some name := p.mapConstName? k
      | throwError "the key type of a map of the policy takes arguments, so it has no constant map"
    let id := mkIdent (Lean.Name.mkSimple (Policy.lastComponent name))
    let tps? ← insnParams #[("v", true, .type)]
    let doc? := some (mkDoc "The map that holds `value` at every key.")
    `(dynDecl| $[$doc?:docComment]? pure insn $id:ident $[$tps?:dynInsnParams]?
        (value : $(← tyStx #["v"] (.var 0))) : $(← tyStx #["v"] (Policy.mapType k (.var 0))))
  return objects ++ vars ++ consts

/-- The `environment` command for `e`, extending `Vocab`.  A group of several datatypes is declared
`mutual`, so that the admission refuses it by name (`Core.Ref.admit`). -/
def envCommand (cx : Ctx) (e src : Ident) (groups : Array Group) : CommandElabM Command := do
  let ns := mkIdent (Lean.Name.mkSimple cx.policy.targetNamespace)
  let mut decls : Array (TSyntax `dynDecl) := #[← `(dynDecl| namespace $ns:ident)]
  for g in groups do
    let ds ← g.mapM dataDecl
    if ds.size == 1 then decls := decls.push ds[0]!
    else decls := decls.push ⟨mkNode ``DSL.declMutual
      #[mkAtom "mutual", mkNullNode (ds.map (·.raw)), mkAtom "end"]⟩
  for g in groups do
    for d in g do decls := decls ++ (← accessorDecls cx d)
  decls := decls ++ (← heapDecls cx)
  decls := decls.push (← `(dynDecl| end $ns:ident))
  let doc := mkDoc s!"The Core-shaped environment of `{showName src.getId}` under its \
    representation policy, generated by `#dyn_core_env`."
  `(command| $doc:docComment environment $e:ident extends $(rootId `Strata.Dyn.Core.Vocab):ident
      where $decls:dynDecl*)

/-! ## The rules -/

/-- `def n : ty := v` with `@[dyn_sem key]`: public and exposed if the scope is public. -/
def emitRule (key n : Lean.Name) (ty v : Term) : CommandElabM Unit := do
  let k := mkIdent key
  let isPublic := (← getScope).isPublic || !(← getEnv).header.isModule
  let cmd ← if isPublic then
      `(command| @[dyn_sem $k:ident, expose] public def $(rootId n):ident : $ty := $v)
    else `(command| @[dyn_sem $k:ident] def $(rootId n):ident : $ty := $v)
  elabCommand cmd

/-- The rules of the testers and selectors of `d`, and of its initial value, now that
`#dyn_types` gave it its Lean type.  A tester is a pure rule matching on the constructor; a
selector returns the field or faults; the initial value is the first constructor without
fields. -/
def emitRules (cx : Ctx) (envNs : Lean.Name) (d : Data) : CommandElabM Unit := do
  let env ← getEnv
  let full := envNs ++ Lean.Name.mkSimple d.lean
  let some tr := findTypeRule? env full
    | throwError "no Lean type for {showName d.envName}: `#dyn_types` did not generate it"
  let params : Array Ident := d.params.map fun p => mkIdent (Lean.Name.mkSimple p.1)
  let gcx : GenCtx := { types := typesOf env envNs }
  let tyArgs : Array Term := params.map (⟨·.raw⟩)
  let selfTy : Term := Syntax.mkApp (rootId tr.decl)
    ((if tr.takesσ then #[(mkIdent `σ : Term)] else #[]) ++ tyArgs)
  let holes : Array Term := (params ++ (if tr.takesσ then #[mkIdent `σ, mkIdent `σ] else #[])).map
    fun _ => Unhygienic.run `(_)
  let binders (lead : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) :
      CommandElabM (Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
    let σs ← if tr.takesσ then
        pure #[← `(Lean.Parser.Term.bracketedBinderF| {σ : Type}),
               ← `(Lean.Parser.Term.bracketedBinderF| [$(execId "Store") σ])]
      else pure #[]
    let ps ← params.mapM fun p => `(Lean.Parser.Term.bracketedBinderF| {$p:ident : Type})
    return σs ++ lead ++ ps
  let ruleTy (lead : Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) (ret : Term) :
      CommandElabM Term := do `(∀ $(← binders lead)*, $selfTy → $ret)
  let valueTy : CommandElabM Term := do
    let bs ← binders #[]
    if bs.isEmpty then pure selfTy else `(∀ $bs*, $selfTy)
  let rulesNs := envNs.getPrefix ++ Lean.Name.mkSimple (lastString envNs ++ "Rules")
  for h : j in [0:d.ctors.size] do
    let (_, cenv, fields) := d.ctors[j]
    let some lc := tr.ctors[j]? | throwError "constructor {j} of {showName d.envName} has no Lean constructor"
    let shown := showName (leanName (cx.policy.targetName cenv))
    -- The tester.
    let mut alts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
    for h' : k in [0:d.ctors.size] do
      let some kc := tr.ctors[k]? | throwError "constructor {k} of {showName d.envName} has no Lean constructor"
      let fholes : Array Term := (Array.range d.ctors[k].2.2.size).map fun _ => Unhygienic.run `(_)
      let pat ← `(@$(rootId kc) $(holes ++ fholes)*)
      let rhs ← if k == j then `(true) else `(false)
      alts := alts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => $rhs))
    let testerKey := cx.policy.testerName cenv
    let testerLean := Lean.Name.mkSimple (Policy.lastComponent testerKey)
    emitRule (envNs ++ testerLean) (rulesNs ++ testerLean) (← ruleTy #[] (← `(Bool)))
      (← `(fun v => match v with $alts:matchAlt*))
    -- The selectors.
    for h'' : i in [0:fields.size] do
      let (f, fty) := fields[i]
      let fieldTy ← fieldTerm gcx tyArgs fty
      let ret ← `($(execId "Sem") ε E $fieldTy)
      let selKey := cx.policy.selectorName cenv f
      let mut salts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
      for h' : k in [0:d.ctors.size] do
        let some kc := tr.ctors[k]? | throwError "constructor {k} of {showName d.envName} has no Lean constructor"
        let n := d.ctors[k].2.2.size
        if k == j then
          let fs : Array Term := (Array.range n).map fun i => mkIdent s!"f{i}".toName
          let pat ← `(@$(rootId kc) $(holes ++ fs)*)
          salts := salts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => pure $(fs[i]!)))
        else
          let fholes : Array Term := (Array.range n).map fun _ => Unhygienic.run `(_)
          let pat ← `(@$(rootId kc) $(holes ++ fholes)*)
          let msg := Syntax.mkStrLit s!"{showName (leanName selKey)}: expected {shown}"
          salts := salts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat =>
            $(execId "semanticFailure") $msg))
      let selLean := Lean.Name.mkSimple (Policy.lastComponent selKey)
      let lead ← pure #[← `(Lean.Parser.Term.bracketedBinderF| {ε : $(execId "Eff")}),
                        ← `(Lean.Parser.Term.bracketedBinderF| {E : Type})]
      emitRule (envNs ++ selLean) (rulesNs ++ selLean) (← ruleTy lead ret)
        (← `(fun v => match v with $salts:matchAlt*))
  if let some j := d.ctors.findIdx? (·.2.2.isEmpty) then
    let some lc := tr.ctors[j]?
      | throwError "constructor {j} of {showName d.envName} has no Lean constructor"
    let lean := Lean.Name.mkSimple
      (Policy.lastComponent (cx.policy.initialName (lastString d.envName)))
    emitRule (envNs ++ lean) (rulesNs ++ lean) (← valueTy) (← `(@$(rootId lc) $holes*))

/-! ## The world -/

/-- The world of the generated environment: a structure in `rulesNs` named `World` with one
field per part of `parts`, each given with its field, its type and its first value, and a
`HasPart` instance for each. -/
def emitState (envNs : Lean.Name) (parts : Array (Ident × Term × Term)) : CommandElabM Unit := do
  let rulesNs := envNs.getPrefix ++ Lean.Name.mkSimple (lastString envNs ++ "Rules")
  let world := rulesNs ++ `World
  let isPublic := (← getScope).isPublic || !(← getEnv).header.isModule
  let fields ← parts.mapM fun (f, part, initial) =>
    `(Lean.Parser.Command.structExplicitBinder| ($f : $part := $initial))
  let doc := mkDoc "The world of the generated environment: one part per object type and per \
    state variable, generated by `#dyn_core_env`."
  elabCommand (← if isPublic then
      `(command| $doc:docComment public structure $(rootId world):ident where
          $[$fields:structExplicitBinder]*
          deriving Inhabited)
    else
      `(command| $doc:docComment structure $(rootId world):ident where
          $[$fields:structExplicitBinder]*
          deriving Inhabited))
  elabCommand (← `(command| #dyn_world $(rootId world):ident))

/-! ## The heap -/

/-- The Lean value a field or a state variable of the type `t` first holds: `0`, `false`, `""`,
`()`, the empty sequence, the constant map of the value type's, and for a datatype the initial
value the target declares (`Core.Policy.initialName`). -/
partial def initialTerm (cx : Ctx) (rulesNs : Lean.Name) : DSL.Ty → CommandElabM Term
  | .app h args => do
    if h == Base.Int.name then `((0 : Int))
    else if h == Base.Bool.name then `(false)
    else if h == Base.String.name then `("")
    else if h == Base.Unit.name then `(())
    else if h == Base.Sequence.name then `(#[])
    else if h == Vocab.Map.name then
      match args with
      | #[_, v] => `({ eq := fun a b => a == b, default := $(← initialTerm cx rulesNs v) })
      | _ => throwError "`{showEnvName (leanName h)}` takes a key type and a value type"
    else
      let initial := rulesNs ++ Lean.Name.mkSimple
        (Policy.lastComponent (cx.policy.initialName (Policy.lastComponent h)))
      if (← getEnv).contains initial then pure (rootId initial)
      else throwError "`{showEnvName (leanName h)}`, the type of a field or a state variable, \
        has no initial value"
  | _ => throwError "the type of a field or a state variable has no initial value"

/-- `row`'s component `i`, a row being the nested pairs of its fields' values, ended by `()`. -/
def rowField (row : Term) : Nat → CommandElabM Term
  | 0 => `(Prod.fst $row)
  | i + 1 => do rowField (← `(Prod.snd $row)) i

/-- `row` with `v` as its component `i`. -/
def rowWith (row v : Term) : Nat → CommandElabM Term
  | 0 => `(($v, Prod.snd $row))
  | i + 1 => do `((Prod.fst $row, $(← rowWith (← `(Prod.snd $row)) v i)))

/-- The Lean side of an object type: its name, the type of its rows and the row of a new
object, the type of its references and their constructor. -/
structure ObjectTerms where
  name : Term
  row : Term
  initial : Term
  ref : Term
  ctor : Ident

def objectTerms (cx : Ctx) (gcx : GenCtx) (envNs rulesNs : Lean.Name) (o : Policy.Object) :
    CommandElabM ObjectTerms := do
  let some tr := findTypeRule? (← getEnv) (envNs ++ Lean.Name.mkSimple o.name)
    | throwError "no Lean type for the references to {o.name}"
  let some ctor := tr.ctors[0]? | throwError "the references to {o.name} have no constructor"
  return {
    name := Syntax.mkStrLit o.name
    row := ← o.fields.foldrM (fun f acc => do `($(← fieldTerm gcx #[] f.type) × $acc)) (← `(Unit))
    initial := ← o.fields.foldrM (fun f acc => do `(($(← initialTerm cx rulesNs f.type), $acc)))
      (← `(()))
    ref := rootId tr.decl
    ctor := rootId ctor }

/-- The world's parts of the heap: the objects of each type and the value of each state
variable, each with its field, its type and what it first holds.  The key types of the policy's
maps that are datatypes of `groups` get their equality first, which a map's value carries. -/
def heapParts (cx : Ctx) (envNs : Lean.Name) (groups : Array Group) :
    CommandElabM (Array (Ident × Term × Term)) := do
  let p := cx.policy
  let gcx : GenCtx := { types := typesOf (← getEnv) envNs }
  let rulesNs := envNs.getPrefix ++ Lean.Name.mkSimple (lastString envNs ++ "Rules")
  for t in p.objects.flatMap (·.fields.map (·.type)) ++ p.globals.map (·.type) do
    if needsToken gcx.types t then
      throwError "the type of a field or a global holds cells or code pointers, which a world \
        part cannot"
  for k in p.mapKeys do
    let .app h _ := k | continue
    let some d := groups.flatten.find? (dynName ·.envName == h) | continue
    let some tr := findTypeRule? (← getEnv) (envNs ++ Lean.Name.mkSimple d.lean) | continue
    elabCommand (← `(command| deriving instance BEq for $(rootId tr.decl)))
  let objects ← p.objects.mapM fun o => do
    let t ← objectTerms cx gcx envNs rulesNs o
    return (mkIdent (Lean.Name.mkSimple s!"obj_{o.name}"),
      ← `($(rootId ``Strata.Dyn.Core.State.Objects) $t.name $t.row), ← `({}))
  let vars ← p.stateVars.mapM fun g => do
    return (mkIdent (Lean.Name.mkSimple s!"var_{g.name}"),
      ← `($(rootId ``Strata.Dyn.Core.State.Var) $(Syntax.mkStrLit g.name)
          $(← fieldTerm gcx #[] g.type)),
      ← `(⟨$(← initialTerm cx rulesNs g.type)⟩))
  return objects ++ vars

/-- The rules of the heap instructions, of the state variables' reads and writes, and of the
constant maps (`StrataDyn/Core/Heap.lean`). -/
def emitHeap (cx : Ctx) (envNs : Lean.Name) : CommandElabM Unit := do
  let p := cx.policy
  let gcx : GenCtx := { types := typesOf (← getEnv) envNs }
  let rulesNs := envNs.getPrefix ++ Lean.Name.mkSimple (lastString envNs ++ "Rules")
  let leanOf (key : Strata.Dyn.Name) := Lean.Name.mkSimple (Policy.lastComponent key)
  let rule (key : Strata.Dyn.Name) (parts : Array Term) (fnTy v : Term) : CommandElabM Unit := do
    let needs ← parts.mapM fun part =>
      `(Lean.Parser.Term.bracketedBinderF| [$(execId "HasPart") ε.W $part])
    emitRule (envNs ++ leanOf key) (rulesNs ++ leanOf key)
      (← `(∀ {ε : $(execId "Eff")} {E : Type} $needs*, $fnTy)) v
  let shown (key : Strata.Dyn.Name) := Syntax.mkStrLit (showName (leanName key))
  let counter := Syntax.mkStrLit Policy.counterVar.name
  let counterPart ← `($(rootId ``Strata.Dyn.Core.State.Var) $counter Int)
  for o in p.objects do
    let t ← objectTerms cx gcx envNs rulesNs o
    let part ← `($(rootId ``Strata.Dyn.Core.State.Objects) $t.name $t.row)
    let addr ← `(match r with | @$(t.ctor) a => a)
    rule (p.heapOpName o .new) #[part, counterPart] (← `($(execId "Sem") ε E $t.ref))
      (← `($(rootId ``Strata.Dyn.Core.State.Objects.new) $t.name $t.row $counter $(t.ctor)
          $t.initial))
    for f in o.fields, i in [0:o.fields.size] do
      let fieldTy ← fieldTerm gcx #[] f.type
      rule (p.heapOpName o (.get f)) #[part] (← `($t.ref → $(execId "Sem") ε E $fieldTy))
        (← `(fun r => $(rootId ``Strata.Dyn.Core.State.Objects.get) $t.name $t.row
            $(shown (p.heapOpName o (.get f))) (fun row => $(← rowField (← `(row)) i)) $addr))
      rule (p.heapOpName o (.set f)) #[part] (← `($t.ref → $fieldTy → $(execId "Sem") ε E Unit))
        (← `(fun r v => $(rootId ``Strata.Dyn.Core.State.Objects.set) $t.name $t.row
            $(shown (p.heapOpName o (.set f))) (fun row => $(← rowWith (← `(row)) (← `(v)) i))
            $addr))
  for g in p.stateVars do
    let ty ← fieldTerm gcx #[] g.type
    let name := Syntax.mkStrLit g.name
    let part ← `($(rootId ``Strata.Dyn.Core.State.Var) $name $ty)
    rule (p.varGetName g) #[part] (← `($(execId "Sem") ε E $ty))
      (← `($(rootId ``Strata.Dyn.Core.State.Var.get) $name $ty))
    rule (p.varSetName g) #[part] (← `($ty → $(execId "Sem") ε E Unit))
      (← `($(rootId ``Strata.Dyn.Core.State.Var.set) $name $ty))
  for k in p.mapKeys do
    let some key := p.mapConstName? k | throwError "a map's key type takes arguments"
    emitRule (envNs ++ leanOf key) (rulesNs ++ leanOf key)
      (← `(∀ {V : Type}, V → $(rootId ``Strata.Dyn.Core.MapVal) $(← fieldTerm gcx #[] k) V))
      (← `(fun d => { eq := fun a b => a == b, default := d }))

/-! ## The command -/

/-- Elaborate `#dyn_core_env e for src (policy := p)`. -/
def elabCoreEnv (e src : Ident) (policyStx : Term) : CommandElabM Unit := do
  let srcEntry ← resolveEnv src
  let policy ← liftTermElabM <| unsafe Lean.Elab.Term.evalTerm Policy
    (mkConst ``Strata.Dyn.Core.Policy) policyStx
  let env ← getEnv
  let mut kept : Std.HashMap Lean.Name TypeInfo := {}
  for a in ancestry env `Strata.Dyn.Core.Vocab do
    for t in a.types do kept := kept.insert t.envName t
  let cx : Ctx := { policy, kept, types := typesOf env srcEntry.leanNs }
  -- Every source primitive beyond the base has a representation.
  for t in cx.types.toArray.map (·.2) do
    if !t.isData && !kept.contains t.envName then
      match policy.representation? (dynName t.envName) with
      | none => throwErrorAt policyStx "the policy does not say how `{showName t.envName}` is \
          represented; add it to `primitives`"
      | some (.primitive core) =>
        let some c := kept[leanName core]?
          | throwErrorAt policyStx "`{showEnvName (leanName core)}`, the representation of \
              `{showName t.envName}`, is not a type of `Core.Vocab`"
        -- The image stands where the source type stands, applied to its arguments.
        let kinds (u : TypeInfo) : List Bool := u.params.toList.map (·.2.2 == .list)
        unless kinds c == kinds t do
          throwErrorAt policyStx "`{showEnvName (leanName core)}`, the representation of \
            `{showName t.envName}`, takes the parameters {TypeArgElab.kindsText (kinds c)}, but \
            `{showName t.envName}` takes {TypeArgElab.kindsText (kinds t)}"
      | some (.datatype d) =>
        unless t.params.isEmpty do
          throwErrorAt policyStx "`{showName t.envName}` takes parameters, so `{d.name}` \
            cannot represent it"
        -- A value of the name would be read as the base's or the vocabulary's type of it.
        let n := leanName (policy.targetName d.name)
        if kept.contains n then
          throwErrorAt policyStx "`{showEnvName n}`, the representation of \
            `{showName t.envName}`, is named as a type of the base or the vocabulary: the \
            policy's datatypes take names of their own"
  let own := policyGroups cx
  let images ← sourceGroups cx srcEntry
  let all : Std.HashSet Lean.Name :=
    (own ++ images).foldl (fun acc g => acc.insertMany (g.map (·.envName))) {}
  let before ← own.foldlM (checkDeclaredBefore policyStx all) {}
  discard <| images.foldlM (checkDeclaredBefore src all) before
  checkThreaded policyStx policy (own ++ images)
  let groups := own ++ images
  let envNs := (← getCurrNamespace) ++ e.getId
  let handle := rootId (envNs ++ `env)
  let errors : CommandElabM Nat :=
    return (← get).messages.toList.filter (·.severity == .error) |>.length
  -- The target is made whole or not at all: a refusal, an error a step throws or one it logs
  -- undoes every declaration the command made.
  let saved ← getEnv
  let errorsBefore ← errors
  try
    elabCommand (← envCommand cx e src groups)
    if (← errors) > errorsBefore then
      throwErrorAt e "the generated environment does not elaborate; see the errors above"
    let refused ← liftTermElabM <| unsafe Lean.Elab.Term.evalTerm (Option String)
      (mkApp (mkConst ``Option [0]) (mkConst ``String))
      (← `($(rootId ``Strata.Dyn.Core.Ref.admitText?) $handle $policyStx))
    if let some why := refused then throwErrorAt policyStx "the target is not admitted: {why}"
    let target := rootId ``Strata.Dyn.Core.Target
    -- The seal's constructor is private to `Core/Policy.lean`: the generator names it, in a
    -- proof, which a public instance may hold.
    let sealed := mkIdent ``Strata.Dyn.Core.Target.Seal.mk
    -- Under the environment's handle, which no declaration of the environment names: two targets
    -- of one namespace can be imported together, and no type's handle takes the name.
    let inst := mkIdentFrom e (e.getId ++ `env ++ `target)
    elabCommand (← if (← getScope).isPublic || !(← getEnv).header.isModule then
        `(command| public instance $inst:ident : $target $handle := ⟨$policyStx, by exact $sealed⟩)
      else `(command| instance $inst:ident : $target $handle := ⟨$policyStx, by exact $sealed⟩))
    elabCommand (← `(command| #dyn_types $e:ident))
    for g in groups do
      for d in g do emitRules cx envNs d
    if policy.holdsState then emitState envNs (← heapParts cx envNs groups)
    emitHeap cx envNs
    elabCommand (← `(command| #dyn_coverage $e:ident (complete)))
    let sem := mkIdentFrom e (Lean.Name.mkSimple (e.getId.toString (escape := false) ++ "Sem"))
    if !policy.holdsState then
      elabCommand (← `(command| #dyn_sem_table $sem:ident for $e:ident))
    else
      let rulesNs := envNs.getPrefix ++ Lean.Name.mkSimple (lastString envNs ++ "Rules")
      let world := rootId (rulesNs ++ `World)
      elabCommand (← `(command| #dyn_sem_table $sem:ident for $e:ident (world := $world)))
    if (← errors) > errorsBefore then
      throwErrorAt e "the generated target does not elaborate; see the errors above"
  catch ex =>
    setEnv saved
    throw ex

/-- `#dyn_core_env E for Src (policy := p)`: declare `E`, the Core-shaped environment of
`Src` under the policy `p`, with its Lean types, rules and semantic table `ESem`. -/
syntax (name := dynCoreEnv) "#dyn_core_env " ident " for " ident
  " (" &"policy" " := " term ")" : command

elab_rules : command
  | `(#dyn_core_env $e:ident for $src:ident (policy := $p:term)) => elabCoreEnv e src p

end Strata.Dyn.Core

end
