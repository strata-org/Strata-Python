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
-- Matching instruction names needs the environment's representation at code-generation time.
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# Where a module reads, writes and deletes its globals

A global `g` of the module `m` is the entry `"g"` of m's namespace dict, which `py.moduleDict(m)`
gives. The translator writes `g = v` as `py.setItem(py.moduleDict(m), py.strLit("g"), v)` and
`del g` as `py.delItem(py.moduleDict(m), py.strLit("g"))`, and reads a global of a class body or a
PySpec model with `py.getItem` or `py.getOptionalItem` on the dict; a plain name read is
`py.loadGlobal`, which this file doesn't collect.

`Uses.ofModule` checks that a module uses its dict only in these forms, and collects them:

- every `py.moduleDict` names, by a constant, the module itself;
- every use of a `py.moduleDict` result, as `FuncIndex.useCount` counts it (operands and the
  arguments of edges, at any depth, contracts included), is the first operand of a `py.setItem`,
  `py.delItem`, `py.getItem` or `py.getOptionalItem`, and no other operand of it;
- that instruction's key is the result of a `py.strLit` of a constant;
- no ghost's region holds a `py.moduleDict`.

The semantics changes m's dict only through such a `py.setItem` or `py.delItem` once the module
exists, and no other instruction hands the program the dict. When m is `__main__`,
`import __main__` hands the program m's object, but a read of the object's `__dict__`, and a write
or a deletion of its attributes, stop with a gap (`docs/PythonToDyn.md` §5.2). An attribute read on
the object, as in `from __main__ import x`, reads one entry and writes nothing, as `py.loadGlobal`
does, and this file doesn't collect it either. The inlining stage (`Inline.lean`) and the
comprehension-effects check (`CompEffects.lean`) refuse a script that names its own module in an
import. So, in a module that passes, these sites are all the writes and deletes of each global, and
each key is an exact str, whose comparison runs no Python code. Every other read of m's dict writes
nothing: `py.loadGlobal`, an attribute read on m's object, and the reads that some rules make,
such as of `__name__` (§5.2). The two passes read their conditions on globals from these
sites.

The check visits each instruction of the module at most twice and does one hash lookup per operand,
so it takes time linear in the size of the module.
-/

namespace StrataPython.Dyn.GlobalUses

open Strata.Dyn

private def nm {isig : InsnSig Py.env} (r : InsnRef Py.env isig) : Name := r.name

/-- Each block of `fn`, with its position among the function's own blocks, or `none` for a block
nested in a region or in the contract. -/
private def blocksOf (fn : Func Py.env Info) : Array (Option Nat × Block Py.env Info) := Id.run do
  let mut out : Array (Option Nat × Block Py.env Info) := #[]
  for (b, bi) in fn.blocks.zipIdx do
    out := out.push (some bi, b)
    for nb in Instruction.nestedBlocksList b.instrs.toList ++ Terminator.nestedBlocks b.term do
      out := out.push (none, nb)
  for nb in Region.blocksList fn.contract.regions do
    out := out.push (none, nb)
  return out

/-- The string of `v`, if `py.strLit` of a constant made it. -/
private def strLitOf? (fi : FuncIndex Py.env Info) (v : ValId) : Option String :=
  match fi.op? v with
  | some (n, args) => if n == nm Py.strLit.ref && args.size == 1 then args[0]?.bind fi.str? else none
  | none => none

public section

/-- What a dict operation on a module's dict does to its global. -/
inductive Kind where
  | write
  | delete
  | read
  deriving BEq, Repr

/-- What the dict operation named `n` does to its global, and the number of operands it has. -/
private def dictOp? (n : Name) : Option (Kind × Nat) :=
  if n == nm Py.setItem.ref then some (.write, 3)
  else if n == nm Py.delItem.ref then some (.delete, 2)
  else if n == nm Py.getItem.ref then some (.read, 2)
  else if n == nm Py.getOptionalItem.ref then some (.read, 3)
  else none

/-- An instruction that writes, deletes or reads one global through its module's dict. -/
structure Site where
  func : Name
  /-- The position of the instruction's block in the function's own blocks, or `none` for a
  block nested in a region or in the contract. -/
  block : Option Nat
  /-- The instruction's position in its block. -/
  pos : Nat
  /-- The value that a write stores. -/
  value : Option ValId := none

/-- The module's sites, by the global's name. -/
structure Uses where
  writes : Std.HashMap String (Array Site) := {}
  deletes : Std.HashMap String (Array Site) := {}
  reads : Std.HashMap String (Array Site) := {}

/-- Why a module fails the check: where, and what. -/
abbrev Refusal := Info × String

private def pushAt (m : Std.HashMap String (Array Site)) (k : String) (x : Site) :
    Std.HashMap String (Array Site) :=
  m.alter k fun o => some ((o.getD #[]).push x)

namespace Uses

/-- `u` with the sites of the function `fn` of the module `mod`, whose index is `fi`, or why `fn`
uses a module's dict in a way that the check doesn't know. -/
def addFunc (mod : String) (fn : Func Py.env Info) (fi : FuncIndex Py.env Info) (u : Uses) :
    Except Refusal Uses := do
  let blocks := blocksOf fn
  -- The dicts: every `py.moduleDict`, each of the module itself.
  let mut ds : Std.HashSet ValId := {}
  let mut infos : Std.HashMap ValId Info := {}
  for (_, b) in blocks do
    for i in b.instrs do
      if let .apply info d r _ args _ _ := i then
        if r.name == nm Py.moduleDict.ref then
          unless (args[0]?.bind fi.str?) == some mod do
            throw (info, s!"a py.moduleDict of another module than {mod}, or of a module that no \
              constant names")
          ds := ds.insert d.id
          infos := infos.insert d.id info
  if ds.isEmpty then return u
  -- The sites, and how many uses of each dict they account for.
  let mut counted : Std.HashMap ValId Nat := {}
  let mut writes := u.writes
  let mut deletes := u.deletes
  let mut reads := u.reads
  for (bi, b) in blocks do
    for (i, k) in b.instrs.zipIdx do
      let .apply info _ r _ args _ _ := i | continue
      let some (kind, arity) := dictOp? r.name | continue
      let some d := args[0]? | continue
      unless ds.contains d do continue
      unless args.size == arity && (args.extract 1).all (!ds.contains ·) do
        throw (info, "a module's dict used as another operand than the dict of a dict operation")
      let some key := args[1]? | throw (info, "a dict operation without its key")
      let some g := strLitOf? fi key
        | throw (info, "a key of a module's dict that is not a py.strLit of a constant")
      let value := if kind == .write then args[2]? else none
      let site : Site := { func := fn.name, block := bi, pos := k, value }
      match kind with
      | .write => writes := pushAt writes g site
      | .delete => deletes := pushAt deletes g site
      | .read => reads := pushAt reads g site
      counted := counted.insert d (counted.getD d 0 + 1)
  for d in ds do
    unless fi.useCount d == counted.getD d 0 do
      throw (infos.getD d fn.info, "a use of the module's dict that is not the dict of a \
        py.setItem, py.delItem, py.getItem or py.getOptionalItem")
  return { writes, deletes, reads }

/-- The sites of the module `m`, whose name in Python is `mod`, with each function's index in
`ixs`, or why it fails the check. -/
def ofModule (m : Module Py.env Info) (mod : String)
    (ixs : Std.HashMap Name (FuncIndex Py.env Info)) : Except Refusal Uses := do
  for g in m.raw.ghosts do
    for b in Region.blocksList g.regions do
      for i in b.instrs do
        if let .apply info _ r .. := i then
          if r.name == nm Py.moduleDict.ref then throw (info, "a py.moduleDict in a ghost")
  m.raw.funcs.foldlM (init := {}) fun u fn => u.addFunc mod fn (ixs.getD fn.name {})

/-- The sites that write the global `g`. -/
def writesOf (u : Uses) (g : String) : Array Site := u.writes.getD g #[]

/-- The sites that delete the global `g`. -/
def deletesOf (u : Uses) (g : String) : Array Site := u.deletes.getD g #[]

/-- The sites that read the global `g` through the dict. -/
def readsOf (u : Uses) (g : String) : Array Site := u.reads.getD g #[]

/-- Whether the module writes or deletes the global `g` anywhere. -/
def changes (u : Uses) (g : String) : Bool :=
  !(u.writesOf g).isEmpty || !(u.deletesOf g).isEmpty

end Uses

/-- What `i` does to its global, and the global's name, if `i` is a dict operation whose dict is a
`py.moduleDict` result and whose key is a `py.strLit` of a constant, as `fi` defines them. -/
def dictSite? (fi : FuncIndex Py.env Info) (i : Instruction Py.env Info) : Option (Kind × String) :=
  match i with
  | .apply _ _ r _ args _ _ => do
    let (kind, _) ← dictOp? r.name
    let (n, _) ← fi.op? (← args[0]?)
    guard (n == nm Py.moduleDict.ref)
    return (kind, ← strLitOf? fi (← args[1]?))
  | .const .. => none

end

end StrataPython.Dyn.GlobalUses
