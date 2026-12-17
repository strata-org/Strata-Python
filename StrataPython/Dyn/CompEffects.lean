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
public import Std.Data.HashMap
public import Std.Data.HashSet
import StrataDyn.Build
import StrataPython.Dyn.GlobalUses
-- Matching instruction names needs the environment's representation at code-generation time.
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Comprehensions that change no object

The lowering of a comprehension to Strata Core checks its body once, at a representative choice,
and describes its result by terms over the choices. That is sound only if no instruction that a
comprehension runs changes any object after the object was created, except the comprehension's own
additions to its result: an object that an outer `for` clause made counts too.

`check` decides a syntactic rule on a module whose script functions are inlined into `main`, so that
its functions are only the module body and `main`, and only `main` has comprehensions. Every
instruction inside the regions of a `py.listComp`, `py.setComp` or `py.dictComp`, at any depth,
must be one of:

* control, results and constants: `jump`, `branch`, `unreachable`, the returns, `base.ok`,
  `base.error`, `base.unit`;
* new values: the literals, `py.undef`, `py.mkTuple`, `py.mkList`, `py.mkDict`, `py.mkKwargs`,
  `base.refNew`, `py.mkCell`;
* reads and operations on values: `py.requireDefined`, `py.tupleGet`, `py.unpackSeq`,
  `py.getItem`, `py.attr`, `py.truthy`, `py.not`, the comparisons, `py.in`, `py.notIn`, `py.add`,
  `base.refGet`, `py.cellGet`;
* `py.is` and `py.isNot`, only with an operand made by `py.noneLit`;
* `py.loadGlobal`, unless the global is a function of the module;
* `py.excMatch` of a built-in class or a tuple of them;
* `py.pushExcInfo` and `py.popExcept`, the pushes and pops nested in each region: every pop pops
  the innermost open push on its path, and the region leaves with none open;
* the comprehension operations and their clauses and additions;
* the verification instructions, such as `base.declareValue`, which the signature of the
  instruction marks: they have no run-time effect, and only carry claims for a later check;
* `py.call` of a model function in `awsFunctions`, imported into a global that nothing else
  writes, before `main`'s definition in the same block of the module body; of the built-in `len`,
  with one argument and no keywords; or of an attribute `get` that nothing else uses, with one or
  two arguments and no keywords.

The source of each comprehension and `for` clause, when a call made it, directly or through
`py.requireDefined` (a read of a local variable after ref-to-reg), passes the same rule for calls.
This source rule refuses some iterator sources, such as `iter(xs)`, before the lowering does, and
also some fine sources, such as `sorted(xs)`. The guarantee below doesn't rest on it. A call that
makes a source runs either outside every comprehension, so that it is no instruction that a
comprehension runs, or inside one, where the rule for calls applies anyway. The rule also misses a
call behind a join or an operation, such as `iter(xs) if c else xs`.

In the whole module, every import names a module in `modelModules`; every global read is of the
module's own globals, the module uses its namespace dict only as `GlobalUses.lean` checks (so a
global changes only through `py.setItem` and `py.delItem` on its module's dict, and the check finds
each one), and every module reference (`py.qualifiedRef`) is into
`builtins`, each named by constants; there is no `py.setAttr` or `py.delAttr`, and no read of
`setattr` or `delattr`. So a module with an annotated def is refused: the translator stores the
annotations on the new function with `py.setAttr`. The other ways to write an attribute
(`__setattr__`, `__dict__`) rest on admission and on the lowering's tag test of `get`'s receiver.

The rule relies on the trusted entry model-frames (a call of a model function changes no object that
the script can read), and on admission's rules for AWS scripts, which refuse every class that the
script makes (so no special method of the script can run), every write of a module's attribute, and
every way to reach a namespace other than a plain name or a member `M.n` of an imported module
(`globals()`, `vars()`, `locals()`, `__import__`, `__builtins__`, a module's `__dict__`,
`sys.modules`). Then the instructions of the list change no object that the script can read, except
a comprehension's own additions to its result, as long as every value that they read or work on,
other than the cell object that a `py.cellGet` reads, which no other instruction of the list takes,
is of exactly one of the types tuple, list, dict, str, int, float, bool and None: the values that a
comprehension or one of its `for` clauses loops over; the operands of `in`, `not in`, a comparison,
`+`, `not` and a truth test; the tuple that an unpacking reads; the object and the key of an item
read; the object whose attribute is read; the object whose `get` is called, and its arguments; and
the argument of `len`. The same holds for every key, value and element, at any depth, of a tuple,
list or dict that they compare, test or hash, and for every stored key that a dict lookup compares:
a caught exception or an instance of a model's class there could run its own special method. Every
value that they hash is exactly a str, int, bool or None: the keys of a dict display and of a dict
comprehension, the elements of a set comprehension, the key of an item read on a dict, the left
operand of `in` on a dict, and the key that `get` looks up. The lowering must fail a check on every
such value of another type. For example, an iterator, such as the result of `iter(xs)`, is a value
of another type: a comprehension that loops over it consumes it, and a later read of it sees that
change. A value that a model call returns, and every key, value and list element inside it at any
depth, is None or exactly a dict, list, str, int, float or bool, by the premise answer-values. The
guarantee also rests on two assumptions that the runtime's premises don't state yet: a call of a
model function rebinds no variable of a function or a comprehension of the script, and no code that
a model call leaves behind (a raised exception's `__del__`, a trace function) runs after the call.
Since the list holds no store into a cell or into a module's dict, and by model-frames and the first
assumption for model calls, no instruction that a comprehension runs assigns to a variable of `main`
or to a global, and only a `for` clause assigns to its own targets.

`check` gives `Cleared`, which only it can make: the module it checked, and the number of
comprehension operations in it.
-/

namespace StrataPython.Dyn.CompEffects

open Strata.Dyn

public section

/-- A module that `check` accepted, and the number of `py.listComp`, `py.setComp` and
`py.dictComp` instructions in it, at any depth. Only `check` makes one. -/
structure Cleared where
  private mk ::
  module : Module Py.env Info
  comprehensions : Nat

/-- Why `check` refused a module: where, and what. -/
abbrev Refusal := StrataDDM.SourceRange × String

end

private def nm {isig : InsnSig Py.env} (r : InsnRef Py.env isig) : Name := r.name

/-! ## The instructions -/

private def compNames : List Name :=
  [nm Py.listComp.ref, nm Py.setComp.ref, nm Py.dictComp.ref]

/-- The instructions that the rule allows inside a comprehension without a condition. -/
private def plainNames : List Name :=
  [nm Base.Except.ok.ref, nm Base.Except.error.ref, nm Base.Unit.unit.ref,
   nm Base.refNew.ref, nm Base.refGet.ref, nm Py.mkCell.ref, nm Py.cellGet.ref,
   nm Py.strLit.ref, nm Py.intLit.ref, nm Py.floatLit.ref, nm Py.boolLit.ref, nm Py.noneLit.ref,
   nm Py.undef.ref, nm Py.mkTuple.ref, nm Py.mkList.ref, nm Py.mkDict.ref, nm Py.mkKwargs.ref,
   nm Py.requireDefined.ref, nm Py.tupleGet.ref, nm Py.unpackSeq.ref, nm Py.getItem.ref,
   nm Py.attr.ref, nm Py.truthy.ref, nm Py.not_.ref, nm Py.eq.ref, nm Py.notEq.ref, nm Py.lt.ref,
   nm Py.ltE.ref, nm Py.gt.ref, nm Py.gtE.ref, nm Py.in_.ref, nm Py.notIn.ref, nm Py.add.ref,
   nm Py.pushExcInfo.ref,
   nm Py.listComp.ref, nm Py.setComp.ref, nm Py.dictComp.ref, nm Py.compFor.ref,
   nm Py.compIf.ref, nm Py.compAppend.ref, nm Py.compAdd.ref, nm Py.compStore.ref]

/-- The terminators that the rule allows inside a comprehension. -/
private def termNames : List Name :=
  [nm Base.jump.ref, nm Base.branch.ref, nm Base.unreachable.ref]

/-! ## What the module says about each value and global -/

/-- Each value of a function, followed back through `py.requireDefined` to the value it reads,
computed once for all values. -/
private def origins (ix : FuncIndex Py.env Info) : Std.HashMap ValId ValId := Id.run do
  let mut out : Std.HashMap ValId ValId := {}
  for (v, _) in ix.defs.toList do
    if out.contains v then continue
    -- Walk the chain to a value that isn't a `py.requireDefined`, or to one already resolved.
    let mut path : Array ValId := #[]
    let mut cur := v
    let mut res := v
    for _ in [0:ix.defs.size + 1] do
      if let some r := out[cur]? then res := r; break
      match ix.op? cur with
      | some (n, args) =>
        if n == nm Py.requireDefined.ref then
          match args[0]? with
          | some w => path := path.push cur; cur := w
          | none => res := cur; break
        else res := cur; break
      | none => res := cur; break
    for p in path do out := out.insert p res
    out := out.insert cur res
  return out

/-- Where the module body stores into a global: the block of its top-level body, the
instruction's position, and the value stored. -/
private structure Store where
  block : Nat
  pos : Nat
  value : ValId

/-- What the check needs to know about the module. -/
private structure ModIndex where
  /-- The module's Python name, as its `py.moduleDict` and its loads name it. -/
  mod : String
  body : Name
  funcs : Std.HashMap Name (FuncIndex Py.env Info) := {}
  /-- Where the module writes, deletes and reads its globals through its dict. -/
  uses : GlobalUses.Uses := {}
  /-- The module body's closure instructions (`Py.isClosure`), by their result: the block and
  position. -/
  closures : Std.HashMap ValId (Nat × Nat) := {}

/-- The index of the module `m`, or why it uses its dict in a way that `GlobalUses` doesn't
know. -/
private def ModIndex.ofModule (m : Module Py.env Info) (mod : String) (body : Name) :
    Except Refusal ModIndex := do
  let funcs : Std.HashMap Name (FuncIndex Py.env Info) :=
    m.raw.funcs.foldl (init := {}) fun s fn => s.insert fn.name (FuncIndex.ofFunc fn)
  let uses ← match GlobalUses.Uses.ofModule m mod funcs with
    | .ok u => pure u
    | .error (info, msg) => .error (info.range, msg)
  let closures := match m.raw.funcs.find? (·.name == body) with
    | none => {}
    | some fn => fn.blocks.zipIdx.foldl (init := {}) fun cl (b, bi) =>
      b.instrs.zipIdx.foldl (init := cl) fun cl (i, k) => match i with
        | .apply _ d r .. => if Py.isClosure r.name then cl.insert d.id (bi, k) else cl
        | .const .. => cl
  return { mod, body, funcs, uses, closures }

/-- The one store of the global `g`, if the module body's top-level blocks write it once, nothing
else writes it, and nothing deletes it. -/
private def ModIndex.onlyStore? (ix : ModIndex) (g : String) : Option Store :=
  match ix.uses.writesOf g with
  | #[s] =>
    if s.func != ix.body || !(ix.uses.deletesOf g).isEmpty then none
    else match s.block, s.value with
      | some bi, some v => some ⟨bi, s.pos, v⟩
      | _, _ => none
  | _ => none

/-- The globals that the module body stores a closure into: the module's functions. -/
private def ModIndex.funcGlobals (ix : ModIndex) : List String :=
  ix.uses.writes.toList.filterMap fun (g, sites) =>
    let isFn := sites.any fun s => s.func == ix.body && match ix.funcs[ix.body]?, s.value with
      | some fi, some v => match fi.op? v with
        | some (n, _) => Py.isClosure n
        | none => false
      | _, _ => false
    if isFn then some g else none

/-! ## The rule for calls -/

/-- What the rule needs at one function. -/
private structure Ctx where
  mi : ModIndex
  fi : FuncIndex Py.env Info
  /-- The model functions that a comprehension may call, as (module, name). -/
  awsFunctions : Std.HashSet (String × String)
  funcGlobals : List String
  /-- Where `main`'s definition is stored: the module body's block, and its closure instruction's
  position. -/
  mainDef : Option (Nat × Nat)
  /-- Each value followed back through `py.requireDefined`. -/
  origin : Std.HashMap ValId ValId := {}
  /-- Whether the function is the module body. -/
  isBody : Bool := false

private def refuse {β : Type} (info : Info) (msg : String) : Except Refusal β :=
  .error (info.range, msg)

/-- The global that `v` loads, if `py.loadGlobal` of the module's own global made it. -/
private def Ctx.loaded? (c : Ctx) (v : ValId) : Option String :=
  match c.fi.op? v with
  | some (n, args) =>
    if n == nm Py.loadGlobal.ref then
      match args[0]?.bind c.fi.str?, args[1]?.bind c.fi.str? with
      | some md, some g => if md == c.mi.mod then some g else none
      | _, _ => none
    else none
  | none => none

/-- The number of operands of `v` if `op` made it. -/
private def Ctx.arity? (c : Ctx) (op : Name) (v : ValId) : Option Nat := c.fi.arity? op v

/-- Whether the global `g` holds a model function of `awsFunctions`: its only store is of
`py.importFrom` of that function, before `main`'s definition in the same block of the module
body. -/
private def Ctx.modelGlobal (c : Ctx) (g : String) : Bool :=
  match c.mi.onlyStore? g, c.mi.funcs[c.mi.body]?, c.mainDef with
  | some s, some bi, some (mb, mpos) =>
    match bi.op? s.value with
    | some (n, args) =>
      n == nm Py.importFrom.ref && s.block == mb && s.pos < mpos &&
        match args[0]?.bind bi.str?, args[1]?.bind bi.str? with
        | some md, some y => c.awsFunctions.contains (md, y)
        | _, _ => false
    | none => false
  | _, _, _ => false

/-- Whether `v` is a built-in, read by `py.loadGlobal` of a global that the module never writes or
deletes, or a tuple of them: the class operand of `py.excMatch`. -/
private def Ctx.builtinClass (c : Ctx) (v : ValId) : Bool :=
  let isBuiltin (w : ValId) : Bool := match c.loaded? w with
    | some g => !c.mi.uses.changes g
    | none => false
  isBuiltin v || match c.fi.op? v with
    | some (n, args) => n == nm Py.mkTuple.ref && args.all isBuiltin
    | none => false

/-- The rule for a call `py.call(f, t, k)` at `info`. -/
private def Ctx.checkCall (c : Ctx) (info : Info) (f t k : ValId) : Except Refusal Unit := do
  let noKw := c.arity? (nm Py.mkKwargs.ref) k == some 0
  match c.loaded? f with
  | some g =>
    if c.modelGlobal g then return
    if g == "len" && !c.mi.uses.changes "len" &&
        c.arity? (nm Py.mkTuple.ref) t == some 1 && noKw then return
    refuse info s!"a call of {g} in a comprehension or as its source: only the model functions of \
      the AWS calls, len and a get method may be called there"
  | none =>
    match c.fi.op? f with
    | some (n, args) =>
      let n2 := c.arity? (nm Py.mkTuple.ref) t
      if n == nm Py.attr.ref && (args[1]?.bind c.fi.str?) == some "get" &&
          c.fi.uses.getD f 0 == 1 && (n2 == some 1 || n2 == some 2) && noKw then return
      refuse info "a call in a comprehension or as its source of something other than a model \
        function of the AWS calls, len or a get method"
    | none => refuse info "a call in a comprehension or as its source of a value that no \
        instruction made"

/-! ## Pushes and pops -/

/-- Check the pushes and pops of handlers in a region: from its entry, where none is open, each pop
must pop the innermost open push, every block must be reached with one list of open pushes, and the
region must leave with none open. -/
private def checkPairs (blocks : Array (Block Py.env Info)) : Except Refusal Unit := do
  let labels : Std.HashMap Label Nat := blocks.zipIdx.foldl (init := {}) fun m (b, i) =>
    m.insert b.label i
  if blocks.isEmpty then return
  let mut state : Std.HashMap Nat (List ValId) := ({} : Std.HashMap Nat (List ValId)).insert 0 []
  let mut todo : Array Nat := #[0]
  -- Each block is pushed once, when an edge first reaches it and fixes the state at its entry.
  for _ in [0:blocks.size] do
    let some bi := todo.back? | break
    todo := todo.pop
    let some b := blocks[bi]? | continue
    let mut open_ := state.getD bi []
    let mut edges : Array (Info × Target.Raw × List ValId) := #[]
    for i in b.instrs do
      match i with
      | .apply info d r _ args succs _ =>
        for s in succs do edges := edges.push (info, s, open_)
        if r.name == nm Py.pushExcInfo.ref then open_ := d.id :: open_
        else if r.name == nm Py.popExcept.ref then
          match open_, args[0]? with
          | p :: rest, some q =>
            if p == q then open_ := rest
            else refuse info "a pop inside a comprehension that is not of the innermost open push"
          | _, _ => refuse info "a pop inside a comprehension with no push of its own open"
      | .const .. => pure ()
    for s in b.term.succs do edges := edges.push (b.term.info, s, open_)
    for (info, s, st) in edges do
      if s.label == Label.exit then
        unless st.isEmpty do
          refuse info "a region inside a comprehension leaves with a handler's push not popped"
      else match labels[s.label]? with
        | none => refuse info "a transfer to a block outside its region"
        | some j =>
          match state[j]? with
          | some st' =>
            unless st' == st do
              refuse info "a block inside a comprehension reached with different handlers open"
          | none =>
            state := state.insert j st
            todo := todo.push j
  return

/-! ## The walk -/

/-- What the walk counts. -/
private structure Walk where
  comprehensions : Nat := 0

mutual

/-- Check one instruction, `inside` a comprehension or not. -/
private def walkInstr (c : Ctx) (inside : Bool) (i : Instruction Py.env Info) (w : Walk) :
    Except Refusal Walk :=
  match i with
  | .const .. => pure w
  | .apply (isig := σ) info _ r _ args _ ⟨regions⟩ => do
    let n := r.name
    let isComp := compNames.contains n
    if isComp && c.isBody then refuse info "a comprehension in the module body"
    if inside then
      if n == nm Py.call.ref then
        match args[0]?, args[1]?, args[2]? with
        | some f, some t, some k => c.checkCall info f t k
        | _, _, _ => refuse info "a call without its operands"
      else if n == nm Py.is_.ref || n == nm Py.isNot.ref then
        unless args.any (fun v => c.arity? (nm Py.noneLit.ref) v == some 0) do
          refuse info "is or is not inside a comprehension, with no operand None"
      else if n == nm Py.loadGlobal.ref then
        match c.loaded? i.result.id with
        | some g =>
          if c.funcGlobals.contains g then
            refuse info s!"a read of the function {g} inside a comprehension"
        | none => pure ()
      else if n == nm Py.popExcept.ref then pure ()
      -- `py.getItem` is allowed below, but not on the module's dict. The check of `GlobalUses.lean`
      -- makes that dict the first operand of a dict operation only, with a py.strLit key, so
      -- `dictSite?` finds every operation on it.
      else if let some (kind, g) := GlobalUses.dictSite? c.fi i then
        match kind with
        | .write => refuse info s!"a write of the global {g} inside a comprehension"
        | .delete => refuse info s!"a delete of the global {g} inside a comprehension"
        | .read => refuse info s!"a read of the global {g} through the module's dict inside a \
            comprehension"
      else if n == nm Py.excMatch.ref then
        match args[1]? with
        | some cls => unless c.builtinClass cls do
            refuse info "an except clause inside a comprehension whose class is not a built-in"
        | none => refuse info "an except clause without its class"
      else unless plainNames.contains n || σ.verification do
        refuse info s!"{Strata.Dyn.Build.nameText n} inside a comprehension"
    -- The source of a comprehension or a `for` clause, when a call made it.
    if isComp || n == nm Py.compFor.ref then
      if let some src := args[0]? then
        let o := c.origin.getD src src
        if let some (on, oargs) := c.fi.op? o then
          if on == nm Py.call.ref then
            match oargs[0]?, oargs[1]?, oargs[2]? with
            | some f, some t, some k => c.checkCall info f t k
            | _, _, _ => refuse info "a call without its operands"
    let w := if isComp then { w with comprehensions := w.comprehensions + 1 } else w
    walkRegions c (inside || isComp) regions w

private def walkInstrs (c : Ctx) (inside : Bool) :
    List (Instruction Py.env Info) → Walk → Except Refusal Walk
  | [], w => pure w
  | i :: is, w => do
    let w ← walkInstr c inside i w
    walkInstrs c inside is w

private def walkBlocks (c : Ctx) (inside : Bool) :
    List (Block Py.env Info) → Walk → Except Refusal Walk
  | [], w => pure w
  | ⟨_, _, ⟨instrs⟩, .apply info r _ _ _ ⟨tregions⟩, _⟩ :: bs, w => do
    let w ← walkInstrs c inside instrs w
    if inside && !(termNames.contains r.name) then
      refuse info s!"{Strata.Dyn.Build.nameText r.name} inside a comprehension"
    let w ← walkRegions c inside tregions w
    walkBlocks c inside bs w

private def walkRegions (c : Ctx) (inside : Bool) :
    List (Region Py.env Info) → Walk → Except Refusal Walk
  | [], w => pure w
  | ⟨blocks⟩ :: rs, w => do
    if inside then checkPairs blocks
    let w ← walkBlocks c inside blocks.toList w
    walkRegions c inside rs w

end

/-! ## The check -/

public section

/-- Check the comprehensions of `m`, a module whose script functions are inlined into the function
`mainName`: give the module back as `Cleared` if every comprehension keeps the rule, or the first
instruction that breaks it. `modelModules` are the modules that the script may import;
`awsFunctions`, as (module, name), the model functions that a comprehension may call. -/
def check (m : Module Py.env Info) (modelModules : List String)
    (awsFunctions : List (String × String)) (mainName : String := "main") :
    Except Refusal Cleared := do
  let mod := Strata.Dyn.Build.nameText m.raw.name
  let body : Name := .str m.raw.name "<module>"
  let main : Name := .str m.raw.name mainName
  let mi ← ModIndex.ofModule m mod body
  for fn in m.raw.funcs do
    unless fn.name == body || fn.name == main do
      refuse fn.info s!"a function other than the module body and {mainName} is left: \
        {Strata.Dyn.Build.nameText fn.name}"
  -- Every import names a model module; every global or module member read is named by constants;
  -- nothing writes or deletes an attribute. `ModIndex.ofModule` has checked the module's uses of
  -- its dict.
  for fn in m.raw.funcs do
    let some fi := mi.funcs[fn.name]? | continue
    for b in fn.allBlocks do
      for i in b.instrs do
        if let .apply info _ r _ args _ _ := i then
          if r.name == nm Py.setAttr.ref || r.name == nm Py.delAttr.ref then
            -- The translator stores a def's annotations on the closure that it has just made.
            if r.name == nm Py.setAttr.ref && (args[1]?.bind fi.str?) == some "__annotations__" &&
                ((args[0]?.bind fi.op?).map (Py.isClosure ·.1)) == some true then
              refuse info "an annotated def: the translator stores its annotations with an attribute write"
            refuse info "an attribute write or deletion"
          if r.name == nm Py.loadGlobal.ref || r.name == nm Py.qualifiedRef.ref then
            match args[0]?.bind fi.str?, args[1]?.bind fi.str? with
            | some md, some n =>
              if r.name == nm Py.loadGlobal.ref && md != mod then
                refuse info s!"a read of a global of the module {md}, which is not this module"
              -- A module reference reaches the module's members without an import, and only
              -- `builtins`'s are modelled.
              if r.name == nm Py.qualifiedRef.ref && md != "builtins" then
                refuse info s!"a reference into the module {md}, which is not builtins"
              -- Whatever the module writes: while a global is unbound, the load reads the built-in.
              if n == "setattr" || n == "delattr" then
                refuse info s!"a read of the built-in {n}, which writes attributes"
            | _, _ => refuse info "a read of a global or a module member that constants don't name"
          if r.name == nm Py.importModule.ref || r.name == nm Py.importFrom.ref then
            match args[0]?.bind fi.str? with
            | some md => unless modelModules.contains md do
                refuse info s!"an import of {md}, which is not a model module"
            | none => refuse info "an import of a module that no constant names"
  let mainDef := (mi.onlyStore? mainName).bind fun s =>
    match mi.funcs[body]? with
    | some bi => match bi.op? s.value with
      | some (n, _) => if Py.isClosure n then
          (mi.closures[s.value]?).bind fun (b, k) => if b == s.block then some (b, k) else none
        else none
      | none => none
    | none => none
  let funcGlobals := mi.funcGlobals
  let awsSet : Std.HashSet (String × String) := .ofList awsFunctions
  let mut w : Walk := {}
  for fn in m.raw.funcs do
    let some fi := mi.funcs[fn.name]? | continue
    let origin := origins fi
    let isBody := fn.name == body
    let c : Ctx := { mi, fi, awsFunctions := awsSet, funcGlobals, mainDef, origin, isBody }
    w ← walkBlocks c false fn.blocks.toList w
  return ⟨m, w.comprehensions⟩

/-- The text of the trusted entry "comprehension-effects", which a proved run lists. -/
def trustedText : String :=
  "PyHard's comprehension-effects check accepts the script only if, after PyHard inlines the \
  helper functions, every instruction inside the script's comprehensions is on a fixed list. The \
  list holds operations that make a new value, read a value or compare values. It also holds \
  each comprehension's own additions to its result, and the push and pop of an exception \
  handler. It also holds calls of the AWS model functions, of len and of a method named get. \
  Last, it holds the verification instructions, which read no value and change nothing: each \
  one only states a claim for a later check. The list holds no store into a cell or into a \
  module's dict. The check also requires that every push of an exception \
  handler inside a comprehension is popped, innermost first, on every path out of the part of \
  the comprehension that makes the push (the element, a key or a value, a condition, what a for \
  clause runs for each item, or what an if clause runs when its condition holds), exception \
  paths included. If the check accepts the script, then, under the conditions below and by the \
  premise model-frames, the following holds. Once an object that the script's code can read has \
  been created, no instruction that a comprehension runs changes that object, except a \
  comprehension's own additions to its result. This guarantee holds for a script that PyHard's \
  admission pass accepted under its rules for AWS scripts. These rules refuse every class that \
  the script makes, and every write of a module's attribute. They also refuse every way to reach \
  a namespace, except a plain name or a member M.n of an imported module. Examples of these ways \
  are globals(), vars(), locals(), __import__, __builtins__, a module's __dict__ and \
  sys.modules. The guarantee also needs the lowering's statement, which the verify command \
  requires before it relies on this check. The statement includes that the lowering to Strata \
  Core, which runs after this check, fails a check unless the following values are exactly of \
  the types tuple, list, dict, str, int, float, bool or None. These values are every value that \
  one of the listed instructions reads or works on. They are also every key, value and element, \
  at any depth, of a tuple, list or dict that one of these instructions compares, tests or \
  hashes, and every stored key that a dict lookup compares. The values that the instructions \
  read or work on are every value that a comprehension or one of its for clauses loops over, the \
  operands of the operators in, not in, + and not, the operands of a comparison, the value of a \
  truth test, and the tuple that an unpacking reads. They are also the object whose item is read \
  and the key of that item, the object whose attribute is read, the object whose get method is \
  called and the arguments of that call, and the argument of len. The lowering also fails a \
  check unless every value that one of these instructions hashes is exactly a str, int, bool or \
  None. These hashed values are the keys of a dict literal and of a dict comprehension, the \
  elements of a set comprehension, the key of an item read on a dict, the left operand of in on \
  a dict, and the key that get looks up. Every value that a model call returns, and every key, \
  value and list element inside it at any depth, is None or exactly a dict, list, str, int, \
  float or bool, by the premise answer-values. For example, an iterator, such as the result of \
  iter(xs), is a value of another type: a comprehension that loops over an iterator consumes it, \
  and a later read of the iterator sees that change. The guarantee also rests on two assumptions \
  that the runtime's premises don't state yet. A call of a model function rebinds no variable of \
  a function or a comprehension of the script. No code that a model call leaves behind runs \
  after the call has returned or raised, such as a __del__ method of an exception that it \
  raises, or a trace function that it sets. Under these conditions, no instruction that a \
  comprehension runs assigns to a variable of main or to a global variable either, and only a \
  for clause assigns to its own targets. This holds for two reasons. First, the list holds no \
  store into a cell or into a module's dict. \
  Second, by the premise model-frames and the assumption that a call of a \
  model function rebinds no variable of a function or a comprehension of the script, a call of a \
  model function rebinds no name of the script's own module, no variable of main and no target \
  of a for clause."

end

end StrataPython.Dyn.CompEffects
