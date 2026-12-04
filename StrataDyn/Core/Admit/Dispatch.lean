/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Core.Admit.Reader
public import StrataDyn.Core.Accessors

set_option autoImplicit false

/-!
# The conversion's dispatch of a generated environment's operations

The conversion to Core reads an instruction by its own
tables (`Core.Accessors.ofPolicy`), not by the description, so the check also says that it reads
each generated datatype operation as the description's row does: the same constructor for a
tester, the same field for a selector, the same datatype for an initial value, and no such
operation under a name it reads first, as a state variable's read or write, an instruction of
Core's vocabulary or a constant map.  The description takes the first row of a name and the
tables the last constructor of a tester's datatype, so two constructors whose testers share a
name disagree.
-/

namespace Strata.Dyn.Core.Ref

open Exec

public section

namespace Desc

variable {env : Env Unit}
variable (d : Desc)

/-- Whether the conversion reads the name `n` before its accessor tables: as a state variable's
read or write, an instruction of Core's vocabulary, or a constant map
(`StrataDyn/Lower/Convert.lean`, `operation`). -/
@[expose] def readsFirst (p : Policy) (n : Name) : Bool :=
  p.stateVars.any (fun g => p.varGetName g == n || p.varSetName g == n) || isVocabInsn n ||
    p.isMapConst n

/-- Whether the row `g` is a datatype's: a constructor, a case instruction, a tester, a guarded
selector or an initial value. -/
@[expose] def Gen.isData : Gen → Bool
  | .ctor .. | .case _ | .tester .. | .selector .. | .initial _ => true
  | _ => false

/-- The positions of the constructor `c` of the datatype `dt` in `d`. -/
@[expose] def ctorAt (dt c : Name) : Option (Nat × Nat) := do
  let i ← d.datas.findIdx? (·.name == dt)
  let j ← (← d.datas[i]?).ctors.findIdx? (·.name == c)
  pure (i, j)

/-- **The datatype operation the conversion reads `r` as**, under its accessor tables `ix`, in the
order it consults them past the machine's instructions: none for a name it reads first
(`readsFirst`); then an initial value, a constructor, a tester, a guarded selector; none
otherwise. -/
@[expose] def convRead (p : Policy) (ix : Accessors) {isig : InsnSig env} (r : InsnRef env isig) :
    Option Gen :=
  if readsFirst p r.name then none
  else if let some dt := ix.initials[r.name]? then (d.datas.findIdx? (·.name == dt)).map .initial
  else if r.ctorAddr?.isSome then
    d.datas.zipIdx.findSome? fun (dt, i) => (dt.ctors.findIdx? (·.name == r.name)).map (.ctor i)
  else match ix.testers[r.name]?, ix.selectors[r.name]? with
    | some c, _ => (d.ctorAt c.datatype c.name).map fun (i, j) => .tester i j
    | none, some f => (d.ctorAt f.ctor.datatype f.ctor.name).map fun (i, j) => .selector i j f.index
    | none, none => none

/-- **The conversion reads every generated datatype operation of `env` as `d` does**: for each
instruction past the machine's four whose row is a datatype's, the conversion reads it as that
row (`convRead`), and a case instruction, which it has no form for, as none. -/
@[expose] def dispatchAgrees (env : Env Unit) (p : Policy) : Bool :=
  let ix := Accessors.ofPolicy env p
  env.entries.toList.all fun
    | .insn r =>
      (indexIn ([] : List (Name × Unit)) r.name).isSome ||
        match d.ops.lookup r.name with
        | some (.case _) => !readsFirst p r.name && d.convRead p ix r == none
        | some g => !g.isData || d.convRead p ix r == some g
        | none => true
    | _ => true

end Desc

end

end Strata.Dyn.Core.Ref
