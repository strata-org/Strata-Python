/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Core.Vocab

set_option autoImplicit false

/-!
# The heads of the base's and the vocabulary's types

The tags of the base's and the vocabulary's types (`tUnit` to `tMap`), each type's head (`head`),
the shape of an operation that falls through (`insnShape`), and what each name links to among a
list of rules (`indexIn`): what the description of a generated environment and its checks read.
-/

namespace Strata.Dyn.Core.Ref

open Exec

@[expose] public section

abbrev tUnit : Ty := .app 2 []
abbrev tBool : Ty := .app 3 []
abbrev tInt : Ty := .app 4 []
abbrev tFloat : Ty := .app 5 []
abbrev tStr : Ty := .app 6 []
abbrev tSeq (a : Ty) : Ty := .app 7 [a]
abbrev tExc (e a : Ty) : Ty := .app 8 [e, a]
abbrev tLoc : Ty := .app 9 []
abbrev tMap (k v : Ty) : Ty := .app 10 [k, v]

/-- The head of each type of the base and the vocabulary. -/
def head (n : Name) : Option Nat :=
  if n = Base.Ref.name then some 0
  else if n = Base.Fn.name then some 1
  else if n = Base.Unit.name then some 2
  else if n = Base.Bool.name then some 3
  else if n = Base.Int.name then some 4
  else if n = Base.Float64.name then some 5
  else if n = Base.String.name then some 6
  else if n = Base.Sequence.name then some 7
  else if n = Base.Except.name then some 8
  else if n = Base.Loc.name then some 9
  else if n = Vocab.Map.name then some 10
  else none

/-- The shape of an operation that falls through. -/
abbrev insnShape (args : List Ty) (r : Ty) (rs : List (List Ty × Ty) := []) : Shape :=
  ⟨args, none, some r, [], rs⟩

/-- **What each name links to**, as a model's index says, among the rules `rs`: the machine's four
instructions by name, and every other operation to its position in `rs`. -/
def indexIn {β : Type} (rs : List (Name × β)) (n : Name) : Option LinkOp :=
  if n = Base.refNew.name then some .refNew
  else if n = Base.refGet.name then some .refGet
  else if n = Base.refSet.name then some .refSet
  else if n = Base.callCode.name then some .callCode
  else (rs.findIdx? (·.1 == n)).map .impl

end

end Strata.Dyn.Core.Ref
