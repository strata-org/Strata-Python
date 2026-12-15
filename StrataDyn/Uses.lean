/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.WF
public import Std.Data.HashSet
public import Std.Data.HashMap

set_option autoImplicit false

/-!
# What a function uses

The values a block, an instruction or a function uses, one per use, and how often; what a call
calls; and the functions a function holds a code constant of, which are the functions it calls.
Regions count as part of the instruction that owns them, and a function's contract as part of
the function.
-/

namespace Strata.Dyn

public section

variable {env : Env Unit} {α : Type}

/-- The values the block `b` uses, one per use: the operands and the successor arguments of its
instructions and its terminator, not its regions'. -/
def Block.uses (b : Block env α) : Array ValId :=
  b.instrs.flatMap (fun i => i.args ++ i.succs.flatMap (·.args)) ++ b.term.args ++
    b.term.succs.flatMap (·.args)

/-- The values the instruction `i` uses, one per use: its operands and successor arguments and
what its regions' blocks use. -/
def Instruction.uses (i : Instruction env α) : Array ValId :=
  i.args ++ i.succs.flatMap (·.args) ++ (Region.blocksList i.regions.toList).toArray.flatMap (·.uses)

/-- How many times the function `fn` uses each value, regions and contract included. -/
def Func.useCounts (fn : Func env α) : Std.HashMap ValId Nat :=
  fn.allBlocks.foldl (init := {}) fun counts b =>
    b.uses.foldl (fun counts v => counts.insert v (counts.getD v 0 + 1)) counts

/-- The values the function uses: the operands and the successor arguments of every instruction
and terminator, regions and contract included. -/
def Func.usedValues (fn : Func env α) : Std.HashSet ValId :=
  fn.allBlocks.foldl (init := {}) fun used b => b.uses.foldl (·.insert ·) used

/-- The function each code constant among the instructions of the blocks `bs` names, by the
value it defines; their regions' are not among them. -/
def codeConstants (bs : List (Block env α)) : Std.HashMap ValId Name :=
  bs.foldl (init := {}) fun s b => b.instrs.foldl (init := s) fun s i => match i with
    | .const _ d (.func f) => s.insert d.id f
    | _ => s

/-- What a call (`base.callCode`) calls: the function a code constant names, or a code pointer
that no code constant names. -/
inductive CallTarget where
  | code (callee : Name)
  | pointer

/-- The function a call calls by a code constant; none for a code pointer. -/
def CallTarget.callee? : CallTarget → Option Name
  | .code callee => some callee
  | .pointer => none

/-- What `i` calls, if it is a call, with `codes` the function each code constant of its function
names, by the value it defines; none for any other instruction. -/
def Instruction.callTarget? [base ≼ env] (codes : Std.HashMap ValId Name) :
    Instruction env α → Option CallTarget
  | .apply _ _ r _ args _ _ =>
    if r.name == (Base.callCode.ref (e := env)).name then
      some ((args[0]? >>= (codes[·]?)).elim .pointer .code)
    else none
  | .const .. => none

/-- The functions the instructions of `b` hold a code constant of, not those of its regions. -/
def Block.callees (b : Block env α) : List Name :=
  b.instrs.toList.filterMap fun
    | .const _ _ (.func f) => some f
    | _ => none

/-- The functions `fn` holds a code constant of. -/
def Func.callees (fn : Func env α) : List Name :=
  fn.allBlocks.flatMap Block.callees

/-- The constant each `const` instruction of `fn` defines, by its value: in the body, the
contract and their regions. -/
def Func.consts (fn : Func env α) : Std.HashMap ValId Const :=
  fn.allBlocks.foldl (init := {}) fun acc b =>
    b.instrs.foldl (init := acc) fun
      | acc, .const _ d c => acc.insert d.id c
      | acc, _ => acc

/-- The function each code constant of `fn` names, by the value it defines. -/
def Func.codes (fn : Func env α) : Std.HashMap ValId Name :=
  fn.consts.fold (init := {}) fun acc v c => match c with
    | .func f => acc.insert v f
    | _ => acc

end

end Strata.Dyn
