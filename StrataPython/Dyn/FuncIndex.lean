/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.IR
public import StrataDyn.WF
public import StrataDyn.Attr
public import Std.Data.HashMap
import StrataDyn.Env.WF

set_option autoImplicit false

/-!
# What a function says about its values

`FuncIndex.ofFunc fn` collects, over every block of `fn` at any depth, its contract's included, the
instruction that defines each value, the constant each constant instruction holds, and how many times
each value is used, as an operand or as an argument that an edge passes. Value ids are unique only
within a function, so each function has its own index.
-/

namespace StrataPython.Dyn

open Strata.Dyn

public section

/-- One function's definitions, constants and use counts, over every block at any depth. -/
structure FuncIndex (env : Env Unit) (α : Type) where
  defs : Std.HashMap ValId (Instruction env α) := {}
  consts : Std.HashMap ValId Const := {}
  uses : Std.HashMap ValId Nat := {}

namespace FuncIndex

variable {env : Env Unit} {α : Type}

def addUses (ix : FuncIndex env α) (vs : Array ValId) : FuncIndex env α :=
  { ix with uses := vs.foldl (fun u v => u.insert v (u.getD v 0 + 1)) ix.uses }

def ofFunc (fn : Func env α) : FuncIndex env α :=
  fn.allBlocks.foldl (init := {}) fun ix b =>
    let ix := b.instrs.foldl (init := ix) fun ix i =>
      let ix := match i with
        | .const _ d c => { ix with consts := ix.consts.insert d.id c }
        | .apply _ d .. => { ix with defs := ix.defs.insert d.id i }
      (ix.addUses i.args).addUses (i.succs.flatMap (·.args))
    (ix.addUses b.term.args).addUses (b.term.succs.flatMap (·.args))

def useCount (ix : FuncIndex env α) (v : ValId) : Nat := ix.uses.getD v 0

def str? (ix : FuncIndex env α) (v : ValId) : Option String :=
  match ix.consts[v]? with
  | some (.str s) => some s
  | _ => none

def int? (ix : FuncIndex env α) (v : ValId) : Option Int :=
  match ix.consts[v]? with
  | some (.int i) => some i
  | _ => none

def bool? (ix : FuncIndex env α) (v : ValId) : Option Bool :=
  match ix.consts[v]? with
  | some (.bool b) => some b
  | _ => none

/-- The name of the operation that defines `v`, with its operands. -/
def op? (ix : FuncIndex env α) (v : ValId) : Option (Name × Array ValId) :=
  match ix.defs[v]? with
  | some (.apply _ _ r _ args _ _) => some (r.name, args)
  | _ => none

/-- The number of operands of `v`, if the operation `op` made it. -/
def arity? (ix : FuncIndex env α) (op : Name) (v : ValId) : Option Nat :=
  match ix.op? v with
  | some (n, args) => if n == op then some args.size else none
  | none => none

end FuncIndex

end

end StrataPython.Dyn
