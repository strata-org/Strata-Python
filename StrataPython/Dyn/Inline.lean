/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.IR
public import StrataDyn.WF
public import StrataDyn.Attr
public import StrataPython.Dyn.Env
public import StrataPython.Dyn.FuncIndex
public import StrataPython.Dyn.Splice
public import StrataPython.Dyn.Same
public import StrataPython.Dyn.CompShape
import StrataDyn.Build
import StrataPython.Dyn.Sem.Generated.Types
import StrataPython.Dyn.GlobalUses
import StrataDyn.LoopRecordAttr
-- Matching instruction names needs the environment's representation at code-generation time.
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Inlining a script's helper functions into `main`

`stage` replaces the one call of each helper function of a script's module by a copy of the
helper's body, drops the helpers, and checks the result. It runs on the module after ref-to-reg. A
helper is any function of the module other than its body and `main`; `stageWith` takes the helpers
by name instead, and leaves the other functions as they are. Both also take the other modules of
the program (`others`), such as the models of what the script imports, whose claims and code the
stage reads too: a whole-run claim covers the stores into its target wherever the claim sits, so a
claim in another module on the script's global `g` covers the store into `g` that the stage
removes.

The conditions, each checked on the module, fail closed, and give the rule's ID:

* `inline-module-dict`: the module uses its namespace dict only as `GlobalUses.lean` checks: every
  `py.moduleDict` is of the module itself, and is used only as the dict of a `py.setItem`,
  `py.delItem`, `py.getItem` or `py.getOptionalItem` with a `py.strLit` key. So a global changes
  only through `py.setItem` and `py.delItem` on its module's dict, and the check finds each one.
* `inline-helper-def`: the helper's only code pointer is the code of one `py.mkClosure` in the
  module body, with no captured cells; that closure's only use is a `py.setItem` of it into the
  entry `g` of the module's dict, and nothing uses the result of that `py.setItem`; `main`'s
  definition and every helper's lie in one block of the module body, on no cycle of its blocks, every helper's store has the same error target as
  `main`'s, and nothing between `main`'s closure and the last helper's store runs code. So a helper with a default is refused, since `py.mkClosureWithDefaults`
  makes it, and so is an annotated def, since the translator stores its annotations on the closure.
  `main`'s definition meets the same conditions, except that `main` may have defaults, which its own
  prologue binds. `g` is not a name of the `builtins` module, since a few rules read such a name
  from the module's globals before the builtins.
* `inline-helper-rebound`: that store is the module's only write of `g`, and nothing deletes `g`;
  the same holds for `main`'s global.
* `inline-self-module`: every module and global that an instruction names is a constant, and
  nothing but its `py.moduleDict`, its loads and its `py.declareGlobal`s names the script's own
  module, and nothing names a module inside it, such as `u.sub` for the module `u` (an import of
  `u.sub` imports `u` first); the attribute of every `py.declareAttr` is a constant too. The module
  declares no ghost, since the stage reads the code of the module's functions only.
* `inline-helper-signature`: two parameters (the arguments and the keywords) of the types of
  `main`'s arguments and keywords, and `main`'s return type, no contract; one `py.bindArgs`, in the entry block, of the entry's two
  parameters, with no `*args`, no `**kwargs`, every name positional and every default `py.undef`;
  its result read only by `py.tupleGet` with a constant index below the number of names.
* `inline-helper-loop`: the helper has no loop (no `py.loops` attribute, which the translator
  gives a function with a `for` or `while` loop).
* `inline-helper-use`: no claim on `g`, which covers the store that the stage removes: no
  `py.declareGlobal` of `g`, no `py.declareAttr` of an attribute `g` and no `py.declareSubscript` of
  a key `"g"`, on any object (the script's module object and its namespace dict are such objects),
  and no `py.declareSubscript` whose key may be a string that no constant gives: a key other than a
  `py.strLit` of a constant, a literal or a slice, and no claim of a kind that the stage doesn't
  know (`knownClaims`). In `others`, no claim of an attribute `g` or of a key `"g"`, no claim that
  may name any global as above, no ghost, and no instruction that names the script's module, a
  module inside it, or a module that no constant gives (`moduleOperand?`). Exactly one
  `py.loadGlobal` of `g` in the module, in `main`'s body, whose only use is the callee of one
  `py.call` in the same body, with a `py.mkTuple` of exactly as many operands as the helper has
  names, and an empty `py.mkKwargs` that nothing else uses; and no read of `g` through the module's
  dict. After the splice, some path still reaches the call's copy, every loop head and done block
  that `main`'s loop records name, and every `for` or `if` clause and addition of a comprehension
  that is still reached. The splice prunes no block that holds, at any depth, a whole-run claim, a
  verification instruction whose signature is not marked `whenRun`: a pruned block is reached by no
  run, so a when-run claim there (`base.declareValue`, `py.declareAttr`, `py.declareSubscript`) is
  about no run, but a whole-run claim covers stores that the stage keeps (`docs/Dyn.md` of the
  StrataDyn package, §1).
* `inline-main-use`: `main`'s global is read only by one `py.loadGlobal` in the module body, and
  never through the module's dict; the load's only use is the callee of one `py.call`.
* `inline-helper-return`: every return of the helper's own top-level blocks is `ret(%x)`, `%x`
  made in the same block by `base.ok` or `base.error` and used nowhere else.

The fold drops `py.bindArgs`, whose result, under these conditions, is a tuple of the call's
arguments in order, and reads the call's tuple instead. `Splice` makes the copies and takes them back.
After the splice, `stage` checks the module's well-formedness, the shape of its comprehensions
(`CompShape.check`), and that taking the copies back with `Splice.unspliceFunc` gives the input
module exactly, source ranges included (`check`). `check` reads which functions are helpers, their
globals and their definitions from the input module, not from the record, tests the conditions
again on the input and the same `others`, and tests again that no block that the record says the splice pruned holds a
whole-run claim.
-/

namespace StrataPython.Dyn.Inline

open Strata.Dyn
open StrataPython.Dyn.Splice (CopyRecord Dropped)

public section

/-- What the stage removed, so that `check` can take the result back. -/
structure Record where
  /-- Each copy, in the order of `helpers`. -/
  copies : Array (CopyRecord Py.env Info) := #[]
  /-- Each helper's global and function. -/
  helpers : Array (String × Name) := #[]
  /-- The module body's removed instructions: each helper's code pointer, `py.mkClosure`, the
  key's `py.strLit` and the `py.setItem`, with their constants. -/
  stores : Array (Dropped Py.env Info) := #[]

/-- What `stage` gives. -/
inductive Outcome where
  /-- The script breaks a condition: the rule, where, and why. -/
  | refused (rule : String) (range : StrataDDM.SourceRange) (message : String)
  /-- A check of the result failed. -/
  | internal (message : String)
  | ok (m : Module Py.env Info) (record : Record)

end

private def nm {isig : InsnSig Py.env} (r : InsnRef Py.env isig) : Name := r.name

/-! ## Reading the module -/

/-- A refusal, at an annotation. -/
private structure Refusal where
  rule : String
  info : Info
  message : String

private abbrev CheckM := Except Refusal

private def refuse {β : Type} (rule : String) (info : Info) (message : String) : CheckM β :=
  .error ⟨rule, info, message⟩

/-- `m` with `x` added to the array at `k`; the array is changed in place when nothing else holds
it. -/
private def pushAt {κ β : Type} [BEq κ] [Hashable κ] (m : Std.HashMap κ (Array β)) (k : κ) (x : β) :
    Std.HashMap κ (Array β) :=
  m.alter k fun o => some ((o.getD #[]).push x)

/-- Every instruction of the function, at any depth, its contract's included. -/
private def allInstrs (fn : Func Py.env Info) : Array (Instruction Py.env Info) :=
  fn.allBlocks.foldl (init := #[]) fun acc b => acc ++ b.instrs

/-- The two string operands of `py.loadGlobal` and the like. -/
private def strs2 (ix : FuncIndex Py.env Info) (args : Array ValId) : Option (String × String) := do
  let a ← args[0]?.bind ix.str?
  let b ← args[1]?.bind ix.str?
  return (a, b)

/-- The string of `v` when a `py.strLit` of a constant makes it. -/
private def strLit? (ix : FuncIndex Py.env Info) (v : ValId) : Option String :=
  match ix.op? v with
  | some (n, #[c]) => if n == nm Py.strLit.ref then ix.str? c else none
  | _ => none

/-- Whether `v` is a literal other than a string (`py.intLit`, `py.noneLit`, …) or a slice
(`py.mkSlice`): a key of a `py.declareSubscript` that is no string, so it names no global. -/
private def nonStrKey (ix : FuncIndex Py.env Info) (v : ValId) : Bool :=
  match ix.op? v with
  | some (n, _) =>
    n == nm Py.intLit.ref || n == nm Py.floatLit.ref || n == nm Py.boolLit.ref ||
      n == nm Py.bytesLit.ref || n == nm Py.noneLit.ref || n == nm Py.ellipsisLit.ref ||
      n == nm Py.mkSlice.ref
  | none => false

public section

/-- The claim instructions that the stage knows: the verification instructions of `Py.env`, which a
test pins. A claim of any other kind may name any global. -/
def knownClaims : List Name :=
  [nm Base.declareCell.ref, nm Base.declareValue.ref, nm Py.declareCell.ref, nm Py.declareAttr.ref,
    nm Py.declareSubscript.ref, nm Py.declareGlobal.ref]

end

/-- What some functions' claims name: the module and global of each `py.declareGlobal`, and the
attribute of each `py.declareAttr` and the `py.strLit` key of each `py.declareSubscript`, whatever
its object; and why some claim may name any global, if one may (the first such claim). A claim on a
cell or a value (`base.declareCell`, `base.declareValue`, `py.declareCell`) names no global. A claim
whose operand is the module's dict is refused by `inline-module-dict`, which `conditions` checks
before it reads the claims. -/
private structure Claims where
  globals : Std.HashSet (String × String) := {}
  names : Std.HashSet String := {}
  unknown : Option String := none

/-- `c` with what `i` names, if `i` is a claim; `ix` indexes `i`'s function. -/
private def Claims.add (c : Claims) (ix : FuncIndex Py.env Info) (i : Instruction Py.env Info) :
    Claims :=
  let unknown (why : String) : Claims := { c with unknown := c.unknown <|> some why }
  match i with
  | .apply _ _ r _ args _ _ =>
    if !i.isClaim then c
    else if r.name == nm Py.declareGlobal.ref then
      match strs2 ix args with
      | some key => { c with globals := c.globals.insert key }
      | none => unknown "a declaration of a global that no constant names"
    else if r.name == nm Py.declareAttr.ref then
      match args[1]?.bind ix.str? with
      | some a => { c with names := c.names.insert a }
      | none => unknown "a declaration of an attribute that no constant names"
    else if r.name == nm Py.declareSubscript.ref then
      match args[1]?.bind (strLit? ix) with
      | some k => { c with names := c.names.insert k }
      | none =>
        if args[1]?.any (nonStrKey ix) then c
        else unknown "a declaration of an item whose key is neither a literal nor a slice"
    else if knownClaims.contains r.name then c
    else unknown "a declaration of a kind that the stage doesn't know"
  | .const .. => c

/-- What the other modules of the program may claim or read of the script's module: the attributes
and item keys that their claims name, each with the first module whose claim names it; and why one
of them may claim or read any global of the script's module, with that module's name (the first
reason found). -/
private structure Others where
  names : Std.HashMap String String := {}
  why : Option (String × String) := none

/-- A function's definition in the module body: the code pointer, the closure and the store into
the module's dict, each with its position, and the global's name. -/
private structure DefStore where
  gname : String
  block : Nat
  code : Nat × Instruction Py.env Info
  clo : Nat × Instruction Py.env Info
  store : Nat × Instruction Py.env Info

/-- What the conditions read of the module, each collected in one pass. -/
private structure Facts where
  fns : Array (Func Py.env Info)
  ixs : Std.HashMap Name (FuncIndex Py.env Info)
  body : Func Py.env Info
  bix : FuncIndex Py.env Info
  main : Func Py.env Info
  mix : FuncIndex Py.env Info
  mod : String
  /-- Where the module writes, deletes and reads its globals through its dict. -/
  uses : GlobalUses.Uses
  /-- The `py.loadGlobal` instructions of the module, by their two names. -/
  loadsBy : Std.HashMap (String × String) (Array (Name × Instruction Py.env Info)) := {}
  /-- What the module's claims name. -/
  claims : Claims := {}
  /-- What the other modules of the program may claim or read of the module. -/
  others : Others := {}
  /-- The code-pointer constants of the module, by the function they point to. -/
  codesBy : Std.HashMap Name (Array (Name × Instruction Py.env Info)) := {}
  /-- Each value of the module body's top-level blocks: its block and position. -/
  bodyPos : Std.HashMap ValId (Nat × Nat) := {}
  /-- The instructions of the module body and of `main` that use each value, at any depth. -/
  bodyUsers : Std.HashMap ValId (Array (Instruction Py.env Info)) := {}
  mainUsers : Std.HashMap ValId (Array (Instruction Py.env Info)) := {}
  /-- The instruction that defines each value of the module body's top-level blocks, and of every
  block of `main`, with its block's position (in `Func.allBlocks` for `main`). -/
  bodyDefs : Std.HashMap ValId (Nat × Instruction Py.env Info) := {}
  mainDefs : Std.HashMap ValId (Nat × Instruction Py.env Info) := {}

/-- The instructions of `fn` that use each value as an operand, at any depth. -/
private def usersOf (fn : Func Py.env Info) : Std.HashMap ValId (Array (Instruction Py.env Info)) :=
  fn.allBlocks.foldl (init := {}) fun m b => b.instrs.foldl (init := m) fun m i =>
    i.args.foldl (init := m) fun m v => pushAt m v i

/-- The instruction that defines each value of `bs`, with its block's position. -/
private def defsOf (bs : Array (Block Py.env Info)) : Std.HashMap ValId (Nat × Instruction Py.env Info) :=
  bs.zipIdx.foldl (init := {}) fun m (b, bi) => b.instrs.foldl (init := m) fun m i =>
    m.insert i.result.id (bi, i)

/-- The facts of the module, in one pass over it. -/
private def Facts.of (fns : Array (Func Py.env Info)) (ixs : Std.HashMap Name (FuncIndex Py.env Info))
    (body main : Func Py.env Info) (mod : String) (uses : GlobalUses.Uses) : Facts := Id.run do
  let mut loadsBy : Std.HashMap (String × String) (Array (Name × Instruction Py.env Info)) := {}
  let mut claims : Claims := {}
  let mut codesBy : Std.HashMap Name (Array (Name × Instruction Py.env Info)) := {}
  for fn in fns do
    let ix := ixs.getD fn.name {}
    for b in fn.allBlocks do
      for i in b.instrs do
        claims := claims.add ix i
        match i with
        | .const _ _ (.func t) => codesBy := pushAt codesBy t (fn.name, i)
        | .apply _ _ r _ args _ _ =>
          if r.name == nm Py.loadGlobal.ref then
            if let some key := strs2 ix args then
              loadsBy := pushAt loadsBy key (fn.name, i)
        | _ => pure ()
  let bodyPos : Std.HashMap ValId (Nat × Nat) := body.blocks.zipIdx.foldl (init := {}) fun m (b, bi) =>
    b.instrs.zipIdx.foldl (init := m) fun m (i, k) => m.insert i.result.id (bi, k)
  let bodyUsers := usersOf body
  let mainUsers := usersOf main
  let bodyDefs := defsOf body.blocks
  let mainDefs := defsOf main.allBlocks.toArray
  let bix := ixs.getD body.name {}
  let mix := ixs.getD main.name {}
  let facts : Facts := { fns, ixs, body, bix, main, mix, mod, uses }
  let facts := { facts with claims }
  return { facts with loadsBy, codesBy, bodyPos, bodyUsers, mainUsers, bodyDefs, mainDefs }

/-- The definition of the function `f` in the module body, by rule `inline-helper-def`; `isMain`
when `f` is `main`, which may have defaults. -/
private def defStoreOf (F : Facts) (f : Func Py.env Info) (isMain : Bool) : CheckM DefStore := do
  let rule := "inline-helper-def"
  let what := Strata.Dyn.Build.nameText f.name
  let codes := F.codesBy.getD f.name #[]
  let #[(cf, code)] := codes
    | refuse rule f.info s!"{what} is referred to {codes.size} times; only its own definition may"
  unless cf == F.body.name do refuse rule f.info s!"{what} is defined outside the module body"
  let codeId := code.result.id
  unless F.bix.useCount codeId == 1 do refuse rule f.info s!"{what}'s code is used twice"
  let some (bi, ci) := F.bodyPos[codeId]?
    | refuse rule f.info s!"{what} is defined outside the module body's own blocks"
  -- The closure: the one use of the code.
  let some clo := (F.bodyUsers.getD codeId #[]).find? fun i => match i with
      | .apply _ _ r _ args _ _ =>
        Py.isClosure r.name && args[0]? == some codeId
      | .const .. => false
    | refuse rule f.info s!"{what}'s code is not made into a closure"
  let some (kb, ki) := F.bodyPos[clo.result.id]?
    | refuse rule f.info s!"{what}'s code is not made into a closure in the block that holds it"
  unless kb == bi do refuse rule f.info s!"{what}'s code is not made into a closure in its block"
  -- `main`'s prologue, which the stage doesn't change, binds its defaults; a helper's binding is
  -- folded into its copy, so it has none.
  let withDefaults := match clo with
    | .apply _ _ r .. => r.name == nm Py.mkClosureWithDefaults.ref
    | .const .. => false
  if withDefaults && !isMain then
    refuse rule f.info s!"{what} has a default, which its function object keeps"
  let captures := match clo with
    | .apply _ _ r _ args _ _ => Py.closureCaptures r.name args
    | .const .. => #[]
  unless captures.isEmpty do
    refuse rule f.info s!"{what} captures cells: a free variable"
  let cloId := clo.result.id
  -- The translator stores a def's annotations on its closure, so they are a second use.
  if (F.bodyUsers.getD cloId #[]).any (fun i => match i with
      | .apply _ _ r _ args _ _ => r.name == nm Py.setAttr.ref && args[0]? == some cloId &&
          (args[1]?.bind F.bix.str?) == some "__annotations__"
      | .const .. => false) then
    refuse rule f.info s!"{what} has annotations, which the translator stores on its closure"
  unless F.bix.useCount cloId == 1 do refuse rule f.info s!"{what}'s closure has another use"
  let some store := (F.bodyUsers.getD cloId #[]).find? fun i => match i with
      | .apply _ _ r _ args _ _ => r.name == nm Py.setItem.ref && args[2]? == some cloId
      | .const .. => false
    | refuse rule f.info s!"{what}'s closure is not stored"
  let some (sb, si) := F.bodyPos[store.result.id]?
    | refuse rule f.info s!"{what}'s closure is not stored in the block that makes it"
  unless sb == bi do refuse rule f.info s!"{what}'s closure is not stored in the block that makes it"
  -- The store is one of the module's dict writes, which the module's check found.
  let some (.write, g) := GlobalUses.dictSite? F.bix store
    | refuse rule f.info s!"{what}'s closure is stored into other than a global of the module"
  -- The stage removes a helper's store, so nothing may use its result; `main`'s store meets the
  -- same condition.
  unless F.bix.useCount store.result.id == 0 do refuse rule f.info s!"the store of {what} has a use"
  -- Nothing else writes or deletes the global.
  unless (F.uses.deletesOf g).isEmpty do
    refuse "inline-helper-rebound" f.info s!"the global {g} of {what} is deleted"
  unless (F.uses.writesOf g).size == 1 do
    refuse "inline-helper-rebound" f.info s!"the global {g} of {what} is written more than once"
  return ⟨g, bi, (ci, code), (ki, clo), (si, store)⟩

/-- Whether `md` names a module inside the module `mod`, such as `mod.sub`. -/
private def inModule (mod md : String) : Bool := md.startsWith (mod ++ ".")

/-- The instructions that name a module, and those that also name a member of it. -/
private def namesModule (r : Name) : Bool × Bool :=
  if r == nm Py.importModule.ref then (true, false)
  else if r == nm Py.moduleDict.ref then (true, false)
  else if r == nm Py.loadGlobal.ref || r == nm Py.qualifiedRef.ref || r == nm Py.importFrom.ref ||
      r == nm Py.declareGlobal.ref then (true, true)
  else (false, false)

/-- Why `i` names a module or a member that no constant gives, if it does. -/
private def unnamed? (ix : FuncIndex Py.env Info) (i : Instruction Py.env Info) : Option Info :=
  match i with
  | .apply info _ r _ args _ _ =>
    let (mod, member) := namesModule r.name
    if mod && ((args[0]?.bind ix.str?).isNone || (member && (args[1]?.bind ix.str?).isNone)) then
      some info
    else none
  | .const .. => none

public section

/-- The position of the operand of an instruction named `r` that gives a module's name, if it has
one: the module that it imports, whose global or member it reads, writes or claims, whose class it
gives, or that a closure's globals belong to. A test pins that these are the instructions of
`Py.env` with an operand named `module` or `moduleName`. -/
def moduleOperand? (r : Name) : Option Nat :=
  if (namesModule r).1 || r == nm Py.stdClass.ref then some 0
  else if r == nm Py.mkClosure.ref || r == nm Py.mkClosureWithDefaults.ref then some 2
  else none

end

/-- What the modules `others` may claim or read of the script's module `mod`: the names of each
one's claims, from every block of every function at any depth (`Claims.add`), and the first reason
found why one may claim or read any global of `mod`: it declares a ghost, an instruction of it names
`mod` or a module that no constant gives (`moduleOperand?`), or a claim of it may name any
global. -/
private def Others.of (mod : String) (others : Array (Module Py.env Info)) : Others := Id.run do
  let mut o : Others := {}
  for om in others do
    let c := Strata.Dyn.Build.nameText om.raw.name
    let mut why : Option String := if om.raw.ghosts.isEmpty then none else some "declares a ghost"
    let mut claims : Claims := {}
    for fn in om.raw.funcs do
      let ix := FuncIndex.ofFunc fn
      for b in fn.allBlocks do
        for i in b.instrs do
          claims := claims.add ix i
          if let .apply _ _ r _ args _ _ := i then
            if let some k := moduleOperand? r.name then
              match args[k]?.bind ix.str? with
              | none => why := why <|> some "names a module that no constant gives"
              | some md =>
                if md == mod then why := why <|> some "names the script's module"
                else if inModule mod md then
                  why := why <|> some "names a module inside the script's module"
    why := why <|> claims.unknown.map (s!"holds {·}")
    o := { o with why := o.why <|> why.map (c, ·) }
    for a in claims.names do
      o := { o with names := o.names.insertIfNew a c }
  return o

/-- `inline-self-module`: every module and global that an instruction names is a constant, and
nothing but its `py.moduleDict`, its loads and its `py.declareGlobal`s names the script's own
module, and nothing names a module inside it; the attribute of every `py.declareAttr` is a constant
too. -/
private def checkSelfModule (F : Facts) : CheckM Unit := do
  for fn in F.fns do
    let ix := F.ixs.getD fn.name {}
    for b in fn.allBlocks do
      for i in b.instrs do
        if let some info := unnamed? ix i then
          refuse "inline-self-module" info "a module or a global that no constant names"
        if let .apply info _ r _ args _ _ := i then
          if (namesModule r.name).1 && r.name != nm Py.moduleDict.ref &&
              r.name != nm Py.loadGlobal.ref && r.name != nm Py.declareGlobal.ref &&
              (args[0]?.bind ix.str?) == some F.mod then
            refuse "inline-self-module" info "the script names its own module"
          if (namesModule r.name).1 && (args[0]?.bind ix.str?).any (inModule F.mod) then
            refuse "inline-self-module" info "the script names a module inside its own module"
          if r.name == nm Py.declareAttr.ref && (args[1]?.bind ix.str?).isNone then
            refuse "inline-self-module" info "a claim on an attribute that no constant names"

/-- The order rule of `inline-helper-def`: `main`'s definition and every helper's in one block, and
nothing that runs code between `main`'s closure and the last helper's store. `main` can't be
called before its own store. When `main` is defined last, that store follows every helper's;
otherwise no code runs from `main`'s closure to the last helper's store. Either way `main` starts
only after every helper's global holds its closure. -/
private def checkOrder (F : Facts) (mainDef : DefStore) (defs : Array DefStore) : CheckM Unit := do
  let rule := "inline-helper-def"
  let errOf (i : Instruction Py.env Info) : Array (Label × Array ValId) :=
    i.succs.map fun t => (t.label, t.args)
  for d in defs do
    unless d.block == mainDef.block do
      refuse rule F.main.info s!"the helper {d.gname} is defined in another block than main"
    -- Removing the store keeps every edge of the block's other instructions.
    unless errOf d.store.2 == errOf mainDef.store.2 do
      refuse rule F.main.info s!"the helper {d.gname} is stored with another error target than main"
  let last := defs.foldl (fun k d => max k d.store.1) mainDef.clo.1
  let some blk := F.body.blocks[mainDef.block]? | refuse rule F.main.info "no block"
  -- The definitions run once: no path of the module body's own blocks leads from their block back
  -- to it.
  let index : Std.HashMap Label Nat :=
    F.body.blocks.zipIdx.foldl (init := {}) fun m (b, i) => m.insert b.label i
  let mut seen : Std.HashSet Nat := {}
  let mut todo : Array Nat := #[]
  for l in Splice.Block.targets blk do
    if let some j := index[l]? then
      unless seen.contains j do
        seen := seen.insert j
        todo := todo.push j
  -- A block is marked when it is first pushed, so it is popped at most once.
  for _ in [0:F.body.blocks.size] do
    let some j := todo.back? | break
    todo := todo.pop
    if j == mainDef.block then
      refuse rule F.main.info "the helpers are defined in a loop of the module body"
    let some b := F.body.blocks[j]? | continue
    for l in Splice.Block.targets b do
      if let some k := index[l]? then
        unless seen.contains k do
          seen := seen.insert k
          todo := todo.push k
  for (i, k) in blk.instrs.zipIdx do
    unless mainDef.clo.1 ≤ k && k ≤ last do continue
    match i with
    | .const .. => pure ()
    | .apply info _ r _ args _ _ =>
      let ok := k == mainDef.clo.1 || r.name == nm Py.strLit.ref ||
        (r.name == nm Py.setItem.ref && (GlobalUses.dictSite? F.bix i).isSome) ||
        (r.name == nm Py.mkClosure.ref && (Py.closureCaptures r.name args).isEmpty)
      unless ok do refuse rule info "code runs between the definition of main and a helper's"

/-- `inline-main-use`: `main`'s global is written by its definition only, and read only by one load
in the module body, the callee of one call. -/
private def checkMain (F : Facts) (mainDef : DefStore) : CheckM Unit := do
  let rule := "inline-main-use"
  unless (F.uses.readsOf mainDef.gname).isEmpty do
    refuse rule F.main.info "main is read through the module's dict"
  let loads := F.loadsBy.getD (F.mod, mainDef.gname) #[]
  let #[(lf, load)] := loads
    | refuse rule F.main.info s!"main is read {loads.size} times; only the module body may call it"
  unless lf == F.body.name do refuse rule F.main.info "main is read outside the module body"
  let lid := load.result.id
  let callers := F.bodyUsers.getD lid #[]
  let #[.apply _ _ r _ args _ _] := callers | refuse rule F.main.info "main's value is used twice"
  unless r.name == nm Py.call.ref && args[0]? == some lid && F.bix.useCount lid == 1 do
    refuse rule F.main.info "main's value is used other than as the callee of a call"

/-- What the conditions give for one helper. -/
private structure Plan where
  func : Func Py.env Info
  ix : FuncIndex Py.env Info
  defStore : DefStore
  bind : Instruction Py.env Info
  nPos : Nat
  load : Instruction Py.env Info
  call : Instruction Py.env Info
  /-- The binding and the instructions of the entry block that only it needs. -/
  fold : Array (Nat × Instruction Py.env Info)

/-- The helper's half of the fold's preconditions, on the input's helper `f` (`foldCall` is the
call's half). The stage tests both halves, and the un-inlining check tests them again. This half:
one `py.bindArgs` in `f`, in its entry block, of `f`'s two parameters (the arguments and the
keywords), which nothing else uses, with constants for the function's name and the parameters'
names; no `*args`, no `**kwargs`, every name positional, at most as many positional-only names as
names, and a defaults tuple of one `py.undef` of a constant per name; and its result read only by
`py.tupleGet` at a constant index below the number of names. Gives the binding and the number of
names, or where and why a precondition fails. -/
private def foldBinding (f : Func Py.env Info) (ix : FuncIndex Py.env Info) :
    Except (Info × String) (Instruction Py.env Info × Nat) := do
  let what := Strata.Dyn.Build.nameText f.name
  let binds := (allInstrs f).filter fun i => match i with
    | .apply _ _ r .. => r.name == nm Py.bindArgs.ref
    | .const .. => false
  let #[bind] := binds | throw (f.info, s!"{what} binds its arguments {binds.size} times")
  let some entry := f.blocks[0]? | throw (f.info, s!"{what} has no blocks")
  unless entry.instrs.any (·.result.id == bind.result.id) do
    throw (f.info, s!"{what} binds its arguments outside its entry block")
  let .apply info _ _ _ args #[_] #[] := bind | throw (f.info, "a binding with regions")
  let some p0 := f.params[0]? | throw (info, "no parameters")
  let some p1 := f.params[1]? | throw (info, "no parameters")
  unless f.params.size == 2 && args[0]? == some p0.id && args[1]? == some p1.id &&
      ix.useCount p0.id == 1 && ix.useCount p1.id == 1 do
    throw (info, s!"{what} uses its raw arguments other than to bind them")
  let some nPosOnly := args[4]?.bind ix.int? | throw (info, "a binding without its counts")
  let some nPos := args[5]?.bind ix.int? | throw (info, "a binding without its counts")
  let some varPos := args[6]?.bind ix.bool? | throw (info, "a binding without its flags")
  let some varKw := args[7]?.bind ix.bool? | throw (info, "a binding without its flags")
  let names := args.size - 8
  unless (args[3]?.bind ix.str?).isSome &&
      (List.range names).all (fun j => (args[8 + j]?.bind ix.str?).isSome) do
    throw (info, s!"{what}'s binding names the function or a parameter by other than a constant")
  if varPos then throw (info, s!"{what} has a *args parameter")
  if varKw then throw (info, s!"{what} has a **kwargs parameter")
  unless nPos == names do throw (info, s!"{what} has a keyword-only parameter")
  unless 0 ≤ nPosOnly && nPosOnly ≤ nPos do throw (info, "a binding with inconsistent counts")
  -- No defaults: the defaults tuple holds `py.undef` only.
  let some dflt := args[2]? | throw (info, "a binding without defaults")
  match ix.op? dflt with
  | some (n, ds) =>
    unless n == nm Py.mkTuple.ref && ds.all (fun d => (ix.op? d).map (·.1) == some (nm Py.undef.ref)) do
      throw (info, s!"{what} has a parameter with a default")
    unless ds.all (fun d => ((ix.op? d).map (·.2.all (fun x => (ix.str? x).isSome))).getD false) do
      throw (info, s!"{what}'s defaults name a parameter by other than a constant")
    unless ds.size == names do throw (info, s!"{what}'s defaults don't have one entry per name")
  | none => throw (info, s!"{what}'s defaults are not a tuple")
  -- The bound tuple is read only by `py.tupleGet` at a constant index below `nPos`.
  let bound := bind.result.id
  for b in f.allBlocks do
    for i in b.instrs do
      if i.args.contains bound || i.succs.any (·.args.contains bound) then
        match i with
        | .apply _ _ r _ #[t, k] #[] #[] =>
          let idx := ix.int? k
          unless r.name == nm Py.tupleGet.ref && t == bound && idx.isSome &&
              idx.getD (-1) ≥ 0 && idx.getD 0 < nPos do
            throw (info, s!"{what} uses its bound arguments other than one by one")
        | _ => throw (info, s!"{what} uses its bound arguments other than one by one")
    if b.term.args.contains bound || b.term.succs.any (·.args.contains bound) then
      throw (info, s!"{what} passes its bound arguments on")
  return (bind, nPos.toNat)

/-- The call's half of the fold's preconditions, on the input's `main`, indexed by `ix`: the call's
tuple `t` has exactly `n` operands, one per name of the helper, and its keywords `k` are an empty
`py.mkKwargs` that nothing but the call uses, so that they are still empty when the call runs.
Gives why it fails, after the helper's name. -/
private def foldCall (ix : FuncIndex Py.env Info) (t k : ValId) (n : Nat) : Except String Unit := do
  unless ix.arity? (nm Py.mkTuple.ref) t == some n do
    throw s!"is called with other than exactly its {n} positional arguments"
  unless ix.arity? (nm Py.mkKwargs.ref) k == some 0 && ix.useCount k == 1 do
    throw "is called with keywords"

/-- `inline-helper-signature` and `inline-helper-loop`: the helper's signature and its binding. -/
private def checkSignature (F : Facts) (f : Func Py.env Info) (ix : FuncIndex Py.env Info) :
    CheckM (Instruction Py.env Info × Nat) := do
  let rule := "inline-helper-signature"
  let what := Strata.Dyn.Build.nameText f.name
  if f.info.attrs.any (·.1 == .str (.str .base "py") "loops") then
    refuse "inline-helper-loop" f.info s!"{what} has a for or while loop"
  unless f.info.attrs.isEmpty do refuse rule f.info s!"{what} has attributes"
  -- The arguments and the keywords are `main`'s last two parameters, after its defaults if it has
  -- any.
  let mainArgs := F.main.params.extract (F.main.params.size - 2) F.main.params.size
  unless !f.extern && f.params.map (·.type) == mainArgs.map (·.type) &&
      f.retType == F.main.retType do
    refuse rule f.info s!"{what} is not a Python function"
  let c := f.contract
  unless c.requires.isEmpty && c.ensures.isEmpty && c.reads.isNone && c.writes.isNone do
    refuse rule f.info s!"{what} has a contract"
  match foldBinding f ix with
  | .ok r => pure r
  | .error (info, msg) => refuse rule info msg

/-- `inline-helper-return`: every return of the helper's own top-level blocks is of a value made
in the same block by `base.ok` or `base.error`, used nowhere else. -/
private def checkReturns (f : Func Py.env Info) (ix : FuncIndex Py.env Info) : CheckM Unit := do
  let rule := "inline-helper-return"
  for b in f.blocks do
    for i in b.instrs do
      if i.succs.any (·.label == Label.exit) then
        match i with
        | .apply info .. => refuse rule info "an instruction of the helper leaves it"
        | .const .. => pure ()
    let .apply info r _ args succs regions := b.term
    if succs.any (·.label == Label.exit) then
      let ok := r.name == nm Base.jump.ref && args.isEmpty && regions.isEmpty &&
        match succs with
        | #[⟨_, #[x]⟩] =>
          ix.useCount x == 1 && b.instrs.any fun i => match i with
            | .apply _ d r' _ #[_] #[] #[] =>
              d.id == x && (r'.name == nm Base.Except.ok.ref || r'.name == nm Base.Except.error.ref)
            | _ => false
        | _ => false
      unless ok do refuse rule info "a return of the helper that the pass doesn't cover"

/-- `inline-helper-use`: the helper's one call, in `main`'s body; `bodyOf` gives the body of each
of `main`'s values. -/
private def checkUse (F : Facts) (bodyOf : Std.HashMap ValId Nat) (f : Func Py.env Info)
    (g : String) (nPos : Nat) : CheckM (Instruction Py.env Info × Instruction Py.env Info) := do
  let rule := "inline-helper-use"
  let what := Strata.Dyn.Build.nameText f.name
  unless (F.uses.readsOf g).isEmpty do
    refuse rule f.info s!"{what} is read through the module's dict"
  if F.claims.globals.contains (F.mod, g) || F.claims.names.contains g then
    refuse rule f.info
      s!"{what} is claimed by a declaration, so inlining it would remove the store that the claim covers"
  if let some why := F.claims.unknown then refuse rule f.info s!"{what} may be claimed by {why}"
  if let some c := F.others.names[g]? then
    refuse rule f.info
      s!"{what} is claimed by a declaration in the module {c}, so inlining it would remove the store \
        that the claim covers"
  if let some (c, why) := F.others.why then
    refuse rule f.info s!"{what} may be claimed or read by the module {c}, which {why}"
  let loads := F.loadsBy.getD (F.mod, g) #[]
  let #[(lf, load)] := loads
    | refuse rule f.info s!"{what} is read {loads.size} times; it must have exactly one call"
  unless lf == F.main.name do refuse rule f.info s!"{what} is called from outside main"
  let lid := load.result.id
  let some lbody := bodyOf[lid]? | refuse rule f.info s!"{what} is read in main's contract"
  let users := F.mainUsers.getD lid #[]
  let #[call] := users | refuse rule f.info s!"{what} is used other than by one call"
  let .apply info _ r _ args succs _ := call | refuse rule f.info "not a call"
  unless r.name == nm Py.call.ref && args.size == 3 && args[0]? == some lid &&
      F.mix.useCount lid == 1 && succs.size == 1 do
    refuse rule info s!"{what} is used other than as the callee of a call"
  unless bodyOf[call.result.id]? == some lbody do
    refuse rule info s!"{what} is read in another body than its call"
  let some t := args[1]? | refuse rule info "a call without arguments"
  let some k := args[2]? | refuse rule info "a call without keywords"
  if let .error msg := foldCall F.mix t k nPos then refuse rule info s!"{what} {msg}"
  return (load, call)

/-! ## The splice -/

/-- The values that only `root` and other values of the result use, `root` included, among those
that `defs` defines in `root`'s block and that `may` allows: the operands that nothing needs once
`root` is gone. An operand joins once every one of its uses is by an instruction already in the
result, so the cost is that of the result's operands. -/
private def deadIds (ix : FuncIndex Py.env Info) (defs : Std.HashMap ValId (Nat × Instruction Py.env Info))
    (root : ValId) (may : ValId → Bool := fun _ => true) : Array ValId := Id.run do
  let some (blk, _) := defs[root]? | return #[root]
  let mut keep : Std.HashSet ValId := ({} : Std.HashSet ValId).insert root
  let mut out : Array ValId := #[root]
  let mut usedBy : Std.HashMap ValId Nat := {}
  let mut todo : Array ValId := #[root]
  -- Each value joins `keep` once, so the loop runs at most once per instruction.
  for _ in [0:defs.size + 1] do
    let some v := todo.back? | break
    todo := todo.pop
    let some (_, i) := defs[v]? | continue
    for a in i.args do
      let n := usedBy.getD a 0 + 1
      usedBy := usedBy.insert a n
      if n == ix.useCount a && !keep.contains a && (defs[a]?.map (·.1)) == some blk && may a then
        keep := keep.insert a
        out := out.push a
        todo := todo.push a
  return out

/-- The instructions of `instrs`, one block, that `deadIds` gives for `root`, with their
positions. -/
private def deadWith (ix : FuncIndex Py.env Info) (instrs : Array (Instruction Py.env Info)) (root : ValId) :
    Array (Nat × Instruction Py.env Info) :=
  let defs : Std.HashMap ValId (Nat × Instruction Py.env Info) :=
    instrs.foldl (init := {}) fun m i => m.insert i.result.id (0, i)
  let keep : Std.HashSet ValId := (deadIds ix defs root).foldl (·.insert ·) {}
  instrs.zipIdx.filterMap fun (i, k) => if keep.contains i.result.id then some (k, i) else none

/-- The largest counter of a label of `fn`, at any depth. -/
private def maxCounter (fn : Func Py.env Info) : Nat :=
  fn.allBlocks.foldl (init := 0) fun k b => match b.label.name with
    | .num _ i => max k i
    | _ => k

/-- The first segments of `fn`'s labels that have no counter: a copy's root must not be one of them,
so that no label of `fn` reads as a copy's. -/
private def strLabelSegs (fn : Func Py.env Info) : Std.HashSet String :=
  fn.allBlocks.foldl (init := {}) fun s b => match b.label.name with
    | .num .. => s
    | n => match Splice.Name.first? n with
      | some x => s.insert x
      | none => s

/-- The body of each value of `main`'s own blocks, numbered in the order `Func.mapBodies` visits
them. -/
private def bodies (fn : Func Py.env Info) : Std.HashMap ValId Nat :=
  let (_, (_, m)) := Splice.Func.mapBodies (σ := Nat × Std.HashMap ValId Nat)
    (fun (n, m) bs => (bs, (n + 1, bs.foldl (init := m) fun m b =>
      b.instrs.foldl (init := m) fun m i => m.insert i.result.id n))) (0, {}) fn
  m

/-- What the splice of one body collects for each copy, by the copy's root. -/
private structure Collected where
  pruned : Std.HashMap String (Array (Nat × Block Py.env Info)) := {}
  dropped : Std.HashMap String (Array (Dropped Py.env Info)) := {}
  prunedHost : Std.HashMap String (Array (Nat × Block Py.env Info)) := {}
  prunedCont : Std.HashMap String (Block Py.env Info) := {}
  prunedLabels : Std.HashSet Label := {}
  /-- The copies after which the splice pruned a block that holds a comprehension's clause or
  addition. -/
  clauseLost : Std.HashSet String := {}
  /-- The copies whose own pruned blocks hold a claim that `keepsClaim` names. -/
  claimLostIn : Std.HashSet String := {}
  /-- The copy that the record names for a pruned block of the host, or its continuation, that
  holds such a claim; `some none` if it names none. -/
  claimLostHost : Option (Option String) := none

/-- Whether a block holds, at its top level, a comprehension's `for` or `if` clause or one of its
additions: the one continuation of a chain region (`CompShape`'s S3). -/
private def holdsClause (b : Block Py.env Info) : Bool :=
  b.instrs.any fun
    | .apply _ _ r .. => r.name == nm Py.compFor.ref || r.name == nm Py.compIf.ref ||
        r.name == nm Py.compAppend.ref || r.name == nm Py.compAdd.ref ||
        r.name == nm Py.compStore.ref
    | .const .. => false

/-- Whether the block `b` holds, at any depth, a claim that the splice may not prune: a whole-run
claim (`Instruction.isWholeRunClaim`).  A when-run claim may go with a block that no run reaches,
since it is then about no run (`docs/Dyn.md` of the StrataDyn package, §1). -/
private def keepsClaim (b : Block Py.env Info) : Bool :=
  (Block.withNestedList [b]).any fun b => b.instrs.any (·.isWholeRunClaim)

/-- One body of `main` with its copies put in: `copies` by call, `drop` the loads, `rootOfLoad`
the copy of each load, `rootOfCall` that of each call, `calleeIndex` each copy block's position in
its callee. -/
private def spliceOne (copies : Std.HashMap ValId (Splice.Copy Py.env Info))
    (drop : Std.HashSet ValId) (rootOfLoad rootOfCall : Std.HashMap ValId String)
    (calleeIndex : Std.HashMap Label (String × Nat × Block Py.env Info))
    (rootOfCont : Std.HashMap Label String) (st : Collected) (bs : Array (Block Py.env Info)) : Array (Block Py.env Info) × Collected :=
  let touched := bs.any fun b => b.instrs.any fun i =>
    copies.contains i.result.id || drop.contains i.result.id
  if !touched then (bs, st) else
  let index : Std.HashMap Label Nat := bs.zipIdx.foldl (init := {}) fun m (b, i) => m.insert b.label i
  let (out, dropped) := Splice.spliceBody copies drop bs
  let (kept, gone) := Splice.prune out
  let firstRoot : Option String := bs.findSome? fun b => b.instrs.findSome? fun i =>
    rootOfCall[i.result.id]?
  let st := dropped.foldl (init := st) fun st d =>
    match rootOfLoad[d.instr.result.id]? with
    | some r => { st with dropped := pushAt st.dropped r d }
    | none => st
  -- A copy of this body whose continuation the prune removed: it never returns normally, so it is
  -- the one that cuts off a clause after it.
  let lostCont : Option String := gone.findSome? fun (_, b) => rootOfCont[b.label]?
  let st := gone.foldl (init := st) fun st (_, b) =>
    let st := { st with prunedLabels := st.prunedLabels.insert b.label }
    let culprit := (rootOfCont[b.label]?).orElse fun _ => lostCont.orElse fun _ => firstRoot
    let st := match holdsClause b, culprit with
      | true, some r => { st with clauseLost := st.clauseLost.insert r }
      | _, _ => st
    let claim := keepsClaim b
    match rootOfCont[b.label]? with
    | some r =>
      let st := if claim && st.claimLostHost.isNone then { st with claimLostHost := some (some r) }
        else st
      { st with prunedCont := st.prunedCont.insert r b }
    | none =>
    match calleeIndex[b.label]?, index[b.label]?, firstRoot with
    | some (r, k, orig), _, _ =>
      let st := if claim then { st with claimLostIn := st.claimLostIn.insert r } else st
      { st with pruned := pushAt st.pruned r (k, orig) }
    | none, some k, some r =>
      let st := if claim && st.claimLostHost.isNone then { st with claimLostHost := some (some r) }
        else st
      { st with prunedHost := pushAt st.prunedHost r (k, b) }
    | _, _, _ =>
      if claim && st.claimLostHost.isNone then { st with claimLostHost := some none } else st
  (kept, st)

/-! ## Taking the result back -/

/-- Each removed function's global and the ids of its definition, read from the input's module
body: the one `const @F` of the module, in the body, whose one use is a `py.mkClosure` with no
cells, whose one use is a `py.setItem` of it into the entry `g` of the module's dict, with the key's
`py.strLit` if nothing else uses it and it is in the store's block. -/
private def definitions (m : Module Py.env Info) (body : Func Py.env Info) (removed : Array Name) :
    Except String (Array (String × Name) × Array ValId) := do
  let codes : Std.HashMap Name (Array (Name × ValId)) := m.raw.funcs.foldl (init := {}) fun acc fn =>
    fn.allBlocks.foldl (init := acc) fun acc b => b.instrs.foldl (init := acc) fun acc i =>
      match i with
      | .const _ d (.func t) => pushAt acc t (fn.name, d.id)
      | _ => acc
  let bx := FuncIndex.ofFunc body
  let users := usersOf body
  let defs := defsOf body.blocks
  let only (v : ValId) : Option (Instruction Py.env Info) :=
    match users[v]? with
    | some #[i] => if bx.useCount v == 1 then some i else none
    | _ => none
  let mut pairs : Array (String × Name) := #[]
  let mut ids : Array ValId := #[]
  for fn in removed do
    let what := Strata.Dyn.Build.nameText fn
    let #[(owner, code)] := codes.getD fn #[]
      | throw s!"{what} has other than one code pointer in the input"
    unless owner == body.name do throw s!"{what}'s code pointer is outside the module body"
    let some (.apply _ cd r _ cargs _ _) := only code
      | throw s!"{what}'s code pointer has other than one use"
    unless r.name == nm Py.mkClosure.ref && (Py.closureCaptures r.name cargs).isEmpty &&
        cargs[0]? == some code do
      throw s!"{what}'s code pointer is used other than by a closure with no cells"
    let some st := only cd.id | throw s!"{what}'s closure has other than one use"
    let .apply _ sd r' _ sargs _ _ := st | throw s!"{what}'s closure has other than one use"
    unless r'.name == nm Py.setItem.ref && sargs.size == 3 && sargs[2]? == some cd.id do
      throw s!"{what}'s closure is used other than by a store"
    -- The module's check, which `conditions` runs on the input, makes every dict of the module its
    -- own.
    let some (.write, g) := GlobalUses.dictSite? bx st
      | throw s!"{what}'s closure is stored into other than a global of the module"
    let some key := sargs[1]? | throw s!"{what}'s store has no key"
    let keyOwn := bx.useCount key == 1 && (defs[key]?.map (·.1)) == (defs[sd.id]?.map (·.1))
    pairs := pairs.push (g, fn)
    ids := ids ++ #[code, cd.id] ++ (if keyOwn then #[key] else #[]) ++ #[sd.id]
  return (pairs, ids)

/-- The module body of the input with the recorded instructions of `record` put back: each is
either one of `defs` (the helpers' code pointers, closures, keys and stores, read from the input)
or a constant, and only recorded instructions use them. -/
private def putBack (f f' : Func Py.env Info) (defs : Array ValId) (stores : Array (Dropped Py.env Info)) :
    Except String (Func Py.env Info) := do
  let bx := FuncIndex.ofFunc f
  let recorded : Std.HashMap ValId (Instruction Py.env Info) :=
    stores.foldl (init := {}) fun m d => m.insert d.instr.result.id d.instr
  unless recorded.size == stores.size do throw "an instruction of the module body is recorded twice"
  let defSet : Std.HashSet ValId := defs.foldl (·.insert ·) {}
  for v in defs do
    unless recorded.contains v do throw "a helper's definition isn't recorded whole"
  let mut usedBy : Std.HashMap ValId Nat := {}
  for (v, i) in recorded do
    match i with
    | .const _ _ (.func _) | .apply .. =>
      unless defSet.contains v do
        throw "a recorded instruction of the module body is not part of a helper's definition"
    | .const .. => pure ()
    for a in i.args do usedBy := usedBy.insert a (usedBy.getD a 0 + 1)
  for (v, _) in recorded do
    unless usedBy.getD v 0 == bx.useCount v do
      throw "a recorded instruction of the module body is used by one that stays"
  let byLabel : Std.HashMap Label (Array (Nat × Instruction Py.env Info)) :=
    stores.foldl (init := {}) fun m d => pushAt m d.label (d.pos, d.instr)
  let mut blocks := f'.blocks
  for (b, j) in f'.blocks.zipIdx do
    if let some ins := byLabel[b.label]? then
      blocks := blocks.set! j { b with instrs := ← Splice.insertAll b.instrs ins }
  return { f' with blocks }

/-- The stage's conditions on `m`, for the helpers `helpers` (function names): the facts of the
module and each helper's plan, in the module's order of functions, with the other modules of the
program `others`. The stage runs them before the splice, and the un-inlining check runs them again
on its input. -/
private def conditions (m : Module Py.env Info) (helpers : Array Name)
    (others : Array (Module Py.env Info)) (mainName : String) : CheckM (Facts × Array Plan) := do
  unless m.raw.ghosts.isEmpty do
    refuse "inline-self-module" m.raw.info "the module declares a ghost"
  let fns := m.raw.funcs
  let mod := Strata.Dyn.Build.nameText m.raw.name
  let bodyN : Name := .str m.raw.name "<module>"
  let mainN : Name := .str m.raw.name mainName
  let some body := fns.find? (·.name == bodyN) | refuse "inline-helper-def" m.raw.info "no module body"
  let some main := fns.find? (·.name == mainN) | refuse "inline-helper-def" m.raw.info s!"no {mainName}"
  let ixs : Std.HashMap Name (FuncIndex Py.env Info) := fns.foldl (init := {}) fun s f => s.insert f.name (FuncIndex.ofFunc f)
  let uses ← match GlobalUses.Uses.ofModule m mod ixs with
    | .ok u => pure u
    | .error (info, msg) => refuse "inline-module-dict" info msg
  -- Only a helper's refusal reads what the other modules hold.
  let F := { Facts.of fns ixs body main mod uses with
    others := if helpers.isEmpty then {} else Others.of mod others }
  checkSelfModule F
  let mainDef ← defStoreOf F main true
  checkMain F mainDef
  let helperSet : Std.HashSet Name := helpers.foldl (·.insert ·) {}
  let helperFns := fns.filter fun f => helperSet.contains f.name
  unless helperFns.size == helpers.size do
    refuse "inline-helper-def" m.raw.info "a named helper isn't a function of the module"
  let bodyOf := bodies main
  let mut plans : Array Plan := #[]
  for f in helperFns do
    let ix := ixs.getD f.name {}
    let d ← defStoreOf F f false
    -- The dataclasses model's generated methods read `hash`, `type`, `super` and `NotImplemented`
    -- from the module's globals first, as CPython's do; removing a helper of that name would change
    -- what they read.
    if StrataPython.Dyn.Sem.Builtin.dictNames.contains d.gname then
      refuse "inline-helper-def" f.info
        s!"the helper {d.gname} has a name of the builtins module, which Dyn's rules may read from \
          the module's globals"
    let (bind, nPos) ← checkSignature F f ix
    checkReturns f ix
    let (load, call) ← checkUse F bodyOf f d.gname nPos
    let fold := deadWith ix ((f.blocks[0]?.map (·.instrs)).getD #[]) bind.result.id
    plans := plans.push { func := f, ix, defStore := d, bind, nPos, load, call, fold }
  checkOrder F mainDef (plans.map (·.defStore))
  return (F, plans)

public section

/-- Whether `m'` with `record` is `m` with its helpers inlined: the removed functions are the
helpers that `m`'s module body defines, and `record` names them so; nothing in `m'` refers to them
or their globals; the module body with the helpers' definitions put back is `m`'s; `main` with its
copies taken back is `m`'s, and each copy, taken back, is its helper, folded at the call that loads
the helper's global; every other function is unchanged. It also tests the stage's conditions again
on `m` and the other modules of the program `others`, and requires each copy's record to be the stage's plan for it: its call, the instructions
that its fold drops, its value ids and label counters, and its entry and continuation labels; and
no block that the record says the splice pruned holds a whole-run claim, which taking the copies
back would not show, since it puts those blocks back. Everything is compared with `m`, not with
`m'` or the record. It takes `m'` to be well formed: `stage` checks that first. -/
def check (m : Module Py.env Info) (m' : Module.Raw Py.env Info) (record : Record)
    (others : Array (Module Py.env Info)) (mainName : String := "main") : Except String Unit := do
  let same := Same.Func.same Same.Info.same
  let bodyN : Name := .str m.raw.name "<module>"
  let mainN : Name := .str m.raw.name mainName
  let mod := Strata.Dyn.Build.nameText m.raw.name
  unless m'.name == m.raw.name && Same.Info.same m'.info m.raw.info &&
      m'.ghosts.size == m.raw.ghosts.size &&
      (m'.ghosts.zip m.raw.ghosts).all (fun (a, b) => Same.Ghost.same Same.Info.same a b) do
    throw "the module's name, annotation or ghosts changed"
  let funcsIn : Std.HashMap Name (Func Py.env Info) := m.raw.funcs.foldl (fun h f => h.insert f.name f) {}
  let outNames : Std.HashSet Name := m'.funcs.foldl (·.insert ·.name) {}
  let removed := (m.raw.funcs.filter fun f => !outNames.contains f.name).map (·.name)
  unless (m.raw.funcs.filter fun f => outNames.contains f.name).map (·.name) == m'.funcs.map (·.name) do
    throw "the functions are not the input's without the helpers"
  let some bodyIn := funcsIn[bodyN]? | throw "no module body in the input"
  unless funcsIn.contains mainN && outNames.contains bodyN && outNames.contains mainN do
    throw "the module body or main is missing from the input or the result"
  let (pairs, defs) ← definitions m bodyIn removed
  unless record.helpers == pairs do
    throw "the recorded helpers are not the removed functions with the globals the input binds them to"
  unless record.copies.size == pairs.size do throw "the copies are not one for each helper"
  let globals : Std.HashSet String := pairs.foldl (·.insert ·.1) {}
  unless globals.size == pairs.size do throw "two helpers have one global"
  -- The stage's conditions, again on the input, and each copy as the stage plans and lays it out:
  -- its call, the instructions that its fold drops, the value ids and label counters above those of
  -- `main` and of the copies before it, and its entry and continuation labels.
  let (F, plans) ← match conditions m removed others mainName with
    | .ok r => pure r
    | .error r => throw s!"the input breaks {r.rule}: {r.message}"
  -- No pruned block holds a whole-run claim: the record's pruned blocks are put back when the
  -- copies are taken back, so the comparison with `m` below doesn't see one that the result lost.
  for c in record.copies do
    if c.pruned.any (keepsClaim ·.2) || c.prunedHost.any (keepsClaim ·.2) ||
        c.prunedCont.any keepsClaim then
      throw s!"the splice of {c.rename.root} pruned a block that holds a whole-run claim"
  let sameI := Same.Instruction.same Same.Info.same
  let mut offset := F.main.names.size
  let mut step := maxCounter F.main + 1
  for (c, p) in record.copies.zip plans do
    let entryLabel := (p.func.blocks[0]?.map (·.label)).getD default
    unless c.rename.offset == offset && c.rename.step == step && c.names == p.func.names.size &&
        c.entry == c.rename.label entryLabel && c.cont == c.rename.cont do
      throw s!"the copy of {c.rename.root} isn't laid out as the stage lays it out"
    unless sameI c.call p.call do throw s!"the recorded call of {c.rename.root} isn't the input's"
    unless c.fold.drop.size == p.fold.size &&
        (c.fold.drop.zip p.fold).all (fun ((k, i), (k', i')) => k == k' && sameI i i') do
      throw s!"the fold of {c.rename.root} drops other instructions than its binding and their operands"
    offset := offset + p.func.names.size
    step := step + maxCounter p.func + 2
  -- Each copy's root, with its helper's global and function: no two copies share a root, no value
  -- of a copy has the name of a value of the input's `main`, and no label of the input's `main`
  -- without a counter starts with a root.
  let some mainIn := funcsIn[mainN]? | throw "no main in the input"
  let mainNames : Std.HashSet Name := mainIn.names.foldl (·.insert ·) {}
  let labelSegs := strLabelSegs mainIn
  let mut helperOf : Std.HashMap String (String × Func Py.env Info) := {}
  for (c, (g, fn)) in record.copies.zip pairs do
    let root := c.rename.root
    let some f := funcsIn[fn]? | throw "a helper that the input lacks"
    if helperOf.contains root || labelSegs.contains root ||
        f.names.any (fun n => mainNames.contains (Splice.Name.under root n)) then
      throw s!"the copy of {g} has the root {root}, whose names another copy or main uses"
    helperOf := helperOf.insert root (g, f)
  -- Nothing in the result names a helper or its global.
  let removedSet : Std.HashSet Name := removed.foldl (·.insert ·) {}
  for f' in m'.funcs do
    let fx := FuncIndex.ofFunc f'
    for b in f'.allBlocks do
      for i in b.instrs do
        match i with
        | .const _ _ (.func t) =>
          if removedSet.contains t then
            throw s!"{Strata.Dyn.Build.nameText f'.name} refers to a removed helper"
        | .apply _ _ r _ args _ _ =>
          if (unnamed? fx i).isSome then
            throw s!"{Strata.Dyn.Build.nameText f'.name} names a module or a global that no constant names"
          if r.name == nm Py.loadGlobal.ref then
            if let some (md, g) := strs2 fx args then
              if md == mod && globals.contains g then
                throw s!"{Strata.Dyn.Build.nameText f'.name} names the helper's global {g}"
          if let some (_, g) := GlobalUses.dictSite? fx i then
            if globals.contains g then
              throw s!"{Strata.Dyn.Build.nameText f'.name} uses the helper's global {g}"
        | .const .. => pure ()
  for f' in m'.funcs do
    let some f := funcsIn[f'.name]? | throw "a function that the input lacks"
    if f.name == bodyN then
      unless same (← putBack f f' defs record.stores) f do throw "the module body isn't the input's"
    else if f.name == mainN then
      let mx := FuncIndex.ofFunc f'
      let records : Std.HashMap Label (CopyRecord Py.env Info) :=
        record.copies.foldl (init := {}) fun r c => r.insert c.entry c
      -- Each copy's call and load, checked by kind and operands.
      for c in record.copies do
        let some (g, _) := helperOf[c.rename.root]? | throw s!"no helper for the copy {c.rename.root}"
        let #[d] := c.dropped.filter fun d => match d.instr with
            | .apply _ _ r .. => r.name == nm Py.loadGlobal.ref
            | _ => false
          | throw s!"the copy of {c.rename.root} has no recorded load"
        -- The other dropped instructions are the load's constant operands.
        let strs : Std.HashMap ValId String := c.dropped.foldl (init := {}) fun m d => match d.instr with
          | .const _ v (.str x) => m.insert v.id x
          | _ => m
        unless c.dropped.all (fun e => match e.instr with
            | .const _ v (.str _) => d.instr.args.contains v.id
            | .apply _ _ r .. => r.name == nm Py.loadGlobal.ref
            | _ => false) do
          throw "a recorded instruction of main other than a load and its constants"
        let str? (v : ValId) : Option String := match strs[v]? with
          | some x => some x
          | none => mx.str? v
        let .apply _ _ r _ cargs _ _ := c.call | throw "a recorded call that is a constant"
        match d.instr with
        | .apply _ ld _ _ largs _ _ =>
          unless r.name == nm Py.call.ref && cargs[0]? == some ld.id &&
              (largs[0]?.bind str?) == some mod && (largs[1]?.bind str?) == some g do
            throw s!"the recorded call of {c.rename.root} isn't a call of its load"
        | _ => throw "a recorded load that is a constant"
        -- The fold removes the binding and only pure instructions that make its operands, and maps
        -- only the binding's result, to the call's tuple.
        let binds := c.fold.drop.filter fun (_, i) => match i with
          | .apply _ _ r .. => r.name == nm Py.bindArgs.ref
          | _ => false
        let #[(_, bind)] := binds | throw s!"the fold of {c.rename.root} has no binding"
        -- A second check of the stage's own drop: the conditions leave in it only constants, the
        -- binding, its defaults tuple and their `py.undef`s.
        unless c.fold.drop.all (fun (_, i) => match i with
            | .const .. => true
            | .apply _ _ r .. => r.name == nm Py.bindArgs.ref || r.name == nm Py.mkTuple.ref ||
                r.name == nm Py.undef.ref) do
          throw s!"the fold of {c.rename.root} removes more than the binding and its operands"
        unless c.rename.subst.size == 1 && c.rename.subst[bind.result.id]? == cargs[1]? do
          throw s!"the fold of {c.rename.root} maps other than the binding to the call's tuple"
      let (main'', callees) ← Splice.unspliceFunc records f'
      -- `main`'s names: the input's, then each copy's under its root.
      let n := f.names.size
      let mut names := f.names
      for c in record.copies do
        let some (_, helper) := helperOf[c.rename.root]? | throw "no helper"
        names := names ++ helper.names.map (Splice.Name.under c.rename.root)
      unless f'.names == names do throw "main's value names are not the input's and the copies'"
      unless same { main'' with names := f'.names.extract 0 n } f do
        throw s!"main, with its copies taken back, isn't the input's: \
          {(Same.Func.diff? Same.Info.same { main'' with names := f'.names.extract 0 n } f).getD ""}"
      for (root, cbs) in callees do
        let some (_, helper) := helperOf[root]? | throw "no helper"
        unless Same.Body.same Same.Info.same cbs helper.blocks do
          throw s!"the helper {root}, rebuilt from its copy, isn't the input's"
      unless callees.size == pairs.size do throw "a helper has no copy"
    else
      unless same f' f do throw s!"{Strata.Dyn.Build.nameText f.name} changed"

end

/-! ## The stage -/

public section

/-- The text of the trusted entry "dyn-inline-helpers", which a proved run lists. -/
def trustedText : String :=
  "PyHard replaces the call of each helper function of the script by a copy of the helper's body, \
  and removes the helper, only when the following checks on the script's Dyn module, and on the \
  Dyn modules of the models that the verifier gets with it, pass. Each \
  helper is a top-level function with plain positional parameters and no defaults. It is bound \
  once, before main starts, and never bound again. Its name is not a name of the builtins \
  module. It is called from exactly one place in main, directly, with only positional arguments, \
  one for each of its parameters. Apart from its definition and that call, nothing in the module \
  loads the helper's global or reads or writes that global. Only the module's body calls main. The \
  module declares no ghost. No claim names a helper's global, and the inlining removes no claim that \
  covers the whole run. No model module declares a ghost, names the script's module, a module \
  inside it or a module that no constant gives, or holds a claim that may name an attribute or an item with a helper's \
  name.\n\n\
  When these checks pass, the following holds under Dyn's Python rules, whatever the calls of \
  model functions return or raise. The module after inlining keeps every claim of the module \
  before inlining, except a claim that is made only on the runs that reach it (a when-run claim), \
  in code that no run reaches once the helpers are inlined. It calls the same model functions as \
  the module before inlining, in the same order and with equal arguments. In both modules, main \
  returns an equal value or raises an equal exception. A run of either module stops with a gap \
  (a point where Dyn's Python rules don't model the program), or never ends, exactly where a run \
  of the other module does, except at the call-depth limit. A copy runs one Python frame \
  shallower than the original helper's body, so at that limit the copy may go on where the \
  original stops. The copy still stops before CPython would raise RecursionError.\n\n\
  This guarantee depends on the trusted entries model-frames and cpython, and on three facts \
  about Dyn's Python rules, each pinned by a test. Model-frames says that a call of a model \
  function rebinds no name of the script's own module, and changes no object that existed before \
  the call and that the script's code can read. Model-frames speaks only of the call itself, so \
  the guarantee also rests on an assumption that the runtime's premises don't state yet: no code \
  that a model call leaves behind runs after the call has returned or raised, such as a __del__ \
  method of an exception that it raises, or a trace function that it sets. The exception being \
  handled is not an object, so model-frames says nothing about it. For the exception being \
  handled, the guarantee depends on cpython: when a call returns or raises, the exception being \
  handled is the same as when the call started. The first fact about Dyn's Python rules is that \
  only the push and pop instructions of exception handlers change the exception being handled. \
  The second is that a module global changes only through a write or a delete of its entry in \
  the module's dict. Every other way to \
  change a module global stops Dyn's machine with a gap. The third is that, apart from the \
  instruction that loads a global and the reads of the module's dict, Dyn's Python rules read \
  a global of the script's own module in three cases only: when the global's name is a name of \
  the builtins module, when a rule tests whether the global's value is a given module, and when \
  the script imports __main__ or reads an attribute of the module object that this import gives \
  it. The inlining stage refuses a script that names its own module in an import. Every other \
  way to read such a global stops Dyn's machine with a gap.\n\n\
  Each time PyHard runs, it undoes the inlining and requires the result to equal the module \
  before inlining exactly, source ranges included, and checks that the code it removed holds no \
  claim that covers the whole run. That the copies keep the module's meaning is \
  tested on Dyn's machine, not proved."

end

/-- The conditions and the splice, for the helpers `helpers` (function names). -/
private def run (m : Module Py.env Info) (helpers : Array Name) (others : Array (Module Py.env Info))
    (mainName : String) : CheckM (Module.Raw Py.env Info × Record) := do
  let (F, plans) ← conditions m helpers others mainName
  let fns := m.raw.funcs
  let bodyN : Name := .str m.raw.name "<module>"
  let mainN : Name := .str m.raw.name mainName
  let body := F.body
  let main := F.main
  let helperSet : Std.HashSet Name := helpers.foldl (·.insert ·) {}
  -- The copies: each takes the value ids and the label counters above those of `main` and of the
  -- copies before it.
  let mut offset := main.names.size
  let mut step := maxCounter main + 1
  let mut names := main.names
  let mut copies : Std.HashMap ValId (Splice.Copy Py.env Info) := {}
  let mut exitsOf : Std.HashMap String (Array (Splice.RemovedExit Py.env Info)) := {}
  let mut rootOfLoad : Std.HashMap ValId String := {}
  let mut rootOfCall : Std.HashMap ValId String := {}
  let mut calleeIndex : Std.HashMap Label (String × Nat × Block Py.env Info) := {}
  let mut renames : Std.HashMap String Splice.Renaming := {}
  let mut rootOfCont : Std.HashMap Label String := {}
  -- Each copy's root is its helper's global, or that global with a suffix when a value of the copy
  -- would have the name of a value of `main`, so that the names stay distinct.
  -- `main`'s value names by their first segment, so that each root's test reads only the names that
  -- start with it.
  let mainByRoot : Std.HashMap String (Array Name) := main.names.foldl (init := {}) fun m n =>
    match Splice.Name.first? n with
    | some x => pushAt m x n
    | none => m
  let labelSegs := strLabelSegs main
  let mut roots : Array String := #[]
  let mut chosen : Std.HashSet String := {}
  for p in plans do
    let g := p.defStore.gname
    let own : Std.HashSet Name := p.func.names.foldl (·.insert ·) {}
    let free (c : String) : Bool := !chosen.contains c && !labelSegs.contains c &&
      (mainByRoot.getD c #[]).all fun n => match Splice.Name.outOf c n with
        | some m => !own.contains m
        | none => true
    let mut root := g
    for k in [1:plans.size + 2] do
      if free root then break
      root := s!"{g}_{k}"
    unless free root do refuse "inline-helper-use" p.func.info s!"no free name for the copy of {g}"
    roots := roots.push root
    chosen := chosen.insert root
  for (p, g) in plans.zip roots do
    let .apply info cd _ _ cargs succs _ := p.call | refuse "inline-helper-use" p.func.info "not a call"
    let some t := cargs[1]? | refuse "inline-helper-use" info "no arguments"
    let some err := succs[0]? | refuse "inline-helper-use" info "a call without an error target"
    let r : Splice.Renaming :=
      { root := g, offset, step, subst := ({} : Std.HashMap ValId ValId).insert p.bind.result.id t }
    let some entry := p.func.blocks[0]? | refuse "inline-helper-signature" p.func.info "no blocks"
    let fold : Splice.Fold Py.env Info := { params := entry.params, drop := p.fold }
    let (copy, exits) ← match Splice.copyBody r fold cd info err p.func.blocks with
      | .ok x => pure x
      | .error e => refuse "inline-helper-return" p.func.info e
    copies := copies.insert cd.id copy
    rootOfCont := rootOfCont.insert copy.cont g
    exitsOf := exitsOf.insert g exits
    for v in deadIds F.mix F.mainDefs p.load.result.id do
      rootOfLoad := rootOfLoad.insert v g
    rootOfCall := rootOfCall.insert cd.id g
    for (b, k) in p.func.blocks.zipIdx do
      calleeIndex := calleeIndex.insert (r.label b.label) (g, k, b)
    renames := renames.insert g r
    names := names ++ p.func.names.map (Splice.Name.under g)
    offset := offset + p.func.names.size
    step := step + maxCounter p.func + 2
  let drop : Std.HashSet ValId := rootOfLoad.fold (init := {}) fun s v _ => s.insert v
  let (main', st) := Splice.Func.mapBodies (spliceOne copies drop rootOfLoad rootOfCall calleeIndex rootOfCont)
    ({} : Collected) main
  let main' := { main' with names }
  -- A copy that the splice pruned is a call that no path reaches once the helpers before it are
  -- inlined. A copy inside a region of a pruned block is gone with that block, so the test reads
  -- the labels of `main'` at any depth.
  let present : Std.HashSet Label := main'.allBlocks.foldl (fun s b => s.insert b.label) {}
  for p in plans do
    if let .apply info cd .. := p.call then
      if let some c := copies[cd.id]? then
        unless present.contains c.entry do
          refuse "inline-helper-use" info
            s!"the call of {p.defStore.gname} can't be reached once the helpers before it are inlined"
  -- A clause or an addition of a comprehension that the splice pruned: its chain region would apply
  -- no continuation. The copy before it never returns normally.
  for (p, g) in plans.zip roots do
    if st.clauseLost.contains g then
      if let .apply info .. := p.call then
        refuse "inline-helper-use" info
          s!"the call of {p.defStore.gname} never returns normally, so the rest of its \
          comprehension can't be reached once it is inlined"
  -- A whole-run claim in a block that the splice pruned: the stage would drop it, though it covers
  -- stores that the stage keeps.
  for (p, g) in plans.zip roots do
    if st.claimLostIn.contains g then
      if let .apply info .. := p.call then
        refuse "inline-helper-use" info
          s!"a claim of {p.defStore.gname} can't be reached once it is inlined"
  if let some culprit := st.claimLostHost then
    let info := match ((plans.zip roots).find? fun (_, g) => some g == culprit).map (·.1.call) with
      | some (.apply info ..) | some (.const info ..) => info
      | none => main.info
    refuse "inline-helper-use" info "a claim of main can't be reached once the helpers are inlined"
  -- A loop of `main` whose head or done block the splice pruned: `main`'s record of that loop would
  -- name a block that is gone.  A record that doesn't read is left to the canonical form's own check
  -- of the records.
  let loops := (LoopRecord.ofAttrs? (.str (.str .base "py") "loops") main.info.attrs).getD []
  for rec in loops do
    for l in rec.head :: rec.done.toList do
      if st.prunedLabels.contains l then
        let culprit := (plans.zip roots).find? fun (_, g) =>
          (st.prunedHost.getD g #[]).any (·.2.label == l)
        let info := match culprit.map (·.1.call) with
          | some (.apply info ..) | some (.const info ..) => info
          | none => main.info
        refuse "inline-helper-use" info
          s!"a loop of main can't be reached once the helpers are inlined"
  -- The records.
  let copyRecords : Array (CopyRecord Py.env Info) := (plans.zip roots).map fun (p, g) =>
    let r := renames.getD g { root := g, offset := 0 }
    let entryParams := (p.func.blocks[0]?.map (·.params)).getD #[]
    let exits := (exitsOf.getD g #[]).filter fun e => !st.prunedLabels.contains e.label
    let entryLabel := (p.func.blocks[0]?.map (·.label)).getD default
    let drop := p.fold
    { rename := r, names := p.func.names.size, call := p.call, entry := r.label entryLabel,
      cont := r.cont,
      fold := { params := entryParams, drop }, exits,
      pruned := st.pruned.getD g #[], dropped := st.dropped.getD g #[],
      prunedHost := st.prunedHost.getD g #[], prunedCont := st.prunedCont[g]? }
  -- The module body without the helpers' definitions. Of a definition, the stage removes only the
  -- store, the closure, the key and the constants that only they use, as the un-inlining check
  -- reads it. Every other instruction that they use stays, even with no other use, such as the
  -- lookup of the module's dict, or an instruction that computes the closure's name.
  let removedIds : Std.HashSet ValId := plans.foldl (init := {}) fun s p =>
    let store := p.defStore.store.2
    let own (v : ValId) : Bool :=
      v == p.defStore.clo.2.result.id || store.args[1]? == some v ||
        (F.bodyDefs[v]?.any fun (_, i) => i matches .const ..)
    (deadIds F.bix F.bodyDefs store.result.id own).foldl (·.insert ·) s
  let mut stores : Array (Dropped Py.env Info) := #[]
  let mut bodyBlocks := body.blocks
  for (b, j) in body.blocks.zipIdx do
    let mut instrs : Array (Instruction Py.env Info) := #[]
    for (i, k) in b.instrs.zipIdx do
      if removedIds.contains i.result.id then stores := stores.push ⟨b.label, k, i⟩
      else instrs := instrs.push i
    bodyBlocks := bodyBlocks.set! j { b with instrs }
  let body' := { body with blocks := bodyBlocks }
  let funcs := fns.filterMap fun f =>
    if helperSet.contains f.name then none
    else if f.name == bodyN then some body'
    else if f.name == mainN then some main'
    else some f
  let record : Record := { copies := copyRecords, helpers := plans.map (fun p => (p.defStore.gname, p.func.name)), stores }
  return ({ m.raw with funcs }, record)

public section

/-- The stage for the helpers `helpers`, given by their function names; the other functions are
left as they are. `others` are the other modules of the program, which the conditions read too. -/
def stageWith (m : Module Py.env Info) (helpers : Array Name) (others : Array (Module Py.env Info))
    (mainName : String := "main") : Outcome :=
  match run m helpers others mainName with
  | .error r => .refused r.rule r.info.range r.message
  | .ok (raw, record) =>
    match raw.check with
    | .error names => .internal s!"the inlined module isn't well formed: {names.map Strata.Dyn.Build.nameText}"
    | .ok m' =>
      match CompShape.check m' with
      | .error e => .internal s!"the inlined module's comprehensions break their shape: {e}"
      | .ok () =>
        match check m m'.raw record others mainName with
        | .error e => .internal s!"taking the copies back doesn't give the input: {e}"
        | .ok () => .ok m' record

/-- The stage: every function of the module other than its body and `main` is a helper. -/
def stage (m : Module Py.env Info) (others : Array (Module Py.env Info)) (mainName : String := "main") :
    Outcome :=
  let bodyN : Name := .str m.raw.name "<module>"
  let mainN : Name := .str m.raw.name mainName
  stageWith m ((m.raw.funcs.map (·.name)).filter fun n => n != bodyN && n != mainN) others mainName

end

end StrataPython.Dyn.Inline
