/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.WF
public import Std.Data.HashSet

set_option autoImplicit false

/-!
# What a function uses

The values a block, an instruction or a function uses, one per use, and how often; and the
functions a function holds a code constant of, which are the functions it calls.  Regions count
as part of the instruction that owns them, and a function's contract as part of the function.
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

/-- The functions `fn` holds a code constant of. -/
def Func.callees (fn : Func env α) : List Name :=
  fn.allBlocks.flatMap fun b => b.instrs.toList.filterMap fun
    | .const _ _ (.func f) => some f
    | _ => none

end

end Strata.Dyn
