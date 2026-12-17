/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Findings
public import StrataPython.Dyn.Verify.Clauses
public import StrataPython.Dyn.CompEffects
public import Strata.Languages.Core.Program

set_option autoImplicit false

/-!
# The lowering's interface

The lowering turns the Dyn modules that reach it into a Strata Core program. It takes a
`LoweringInput`, which only `LoweringInput.of` makes from a clearance of the comprehension-effects
check (`CompEffects.Cleared`) and the model modules: the module that the clearance holds and the
model modules, every one of them without admission's attributes (its verdict `py.admission` and
PyLate's hints `py.hint.*` and `py.hints.*`), and nothing else. So the lowering can't read a hint
as a fact that no trusted entry names, and a clearance can't go with another module than the one
it cleared. The modules keep their verification instructions (`docs/Dyn.md` of the StrataDyn
package, §1): each one is an untrusted claim, which a lowering may check but never uses as a fact.

A lowering states once, as a constant (`Lowering.checksTags`), whether it checks each value's exact
type as that constant's docstring lists, and represents no float; rule U's entries for `nan-key`,
`comprehension-effects` and `model-special-methods` read that statement.

On each run it gives a `Lowered`, a refusal of a construct that it doesn't lower (stage
"lowering", with its rule and range), or its failure, whose text the report shows as the stage's
detail. A `Lowered` is the Core program and its records, which the run reads to describe Strata's
results (`Verifier.lean`):
- each Core assertion's provenance and its property's tag;
- the Core procedure of each Dyn function that a Core call names, with the Core clause of each of
  the function's checked `requires` and `ensures`;
- the approximations, one per instruction that lost behaviours.

A metadata's file range names a site of the source: its file is the module's name and its range is a
byte range in that module's source.

The lowering of this build is `noLowering`: the run ends with "no-verdict", reason "stage-missing",
stage "lowering".
-/

namespace StrataPython.Dyn.Verify

open Strata.Dyn Strata.Dyn.Verify StrataPython.Dyn

public section

@[expose] section

/-! ## The attributes that the lowering doesn't get -/

/-- Whether the attribute key `k` is one of admission's: its verdict (`py.admission`) or a hint of
PyLate's (`py.hint.*`, `py.hints.*`). -/
def isAdmissionKey (k : Name) : Bool :=
  let t := ToDDM.nameText k
  t == "py.admission" || t.startsWith "py.admission." || t.startsWith "py.hint." ||
    t.startsWith "py.hints."

/-- `i` without admission's attributes. -/
def Info.eraseAdmission (i : Info) : Info :=
  { i with attrs := i.attrs.filter (!isAdmissionKey ·.1) }

/-- Module `m` without admission's attributes, at every level, checked again; an error names the
functions that the check finds ill formed. -/
def eraseAdmission (m : Module Py.env Info) : Except String (Module Py.env Info) :=
  match (m.raw.map Info.eraseAdmission).check with
  | .ok m' => .ok m'
  | .error names => .error s!"the module {ToDDM.nameText m.raw.name} without admission's \
      attributes isn't well formed: {names.toList.map ToDDM.nameText}"

/-- Whether module `m` holds an attribute of admission: on the module, a ghost, a function, or a
block, an instruction or a terminator at any depth, its contract's included. -/
def hasAdmissionAttrs (m : Module.Raw Py.env Info) : Bool :=
  let bad (i : Info) : Bool := i.attrs.any (isAdmissionKey ·.1)
  let instrBad : Instruction Py.env Info → Bool
    | .const i .. | .apply i .. => bad i
  let blockBad (b : Block Py.env Info) : Bool := bad b.info || bad b.term.info || b.instrs.any instrBad
  bad m.info || m.ghosts.any (bad ·.info) || m.funcs.any fun f => bad f.info || f.allBlocks.any blockBad

/-! ## The output -/

/-- A Core clause of a Dyn function's clause: the Core clause's label, and the Dyn clause's range in
its module's source, when the lowering gives one. -/
structure CoreClause where
  label : String
  site : Option Site := none
  deriving DecidableEq, Repr, Inhabited

/-- The Core procedure of a Dyn function, by its Core clauses: the Core clause of each checked
`requires` and each checked `ensures` of the Dyn function, in order. -/
structure CoreProc where
  requires : Array CoreClause := #[]
  ensures : Array CoreClause := #[]
  deriving Repr, Inhabited

/-- What the lowering says that a Core assertion checks: its provenance, and its property's tag. -/
structure AssertRecord where
  provenance : Provenance
  property : Option String := none
  deriving Repr, Inhabited

/-- What the lowering gives. -/
structure Lowered where
  program : Core.Program
  /-- The record of each assertion of `program`, by its label. -/
  asserts : Std.HashMap String AssertRecord := {}
  /-- The Core procedure of each Dyn function that a Core call names, or whose checked `ensures`
  the program checks. -/
  procedures : Std.HashMap Callee CoreProc := {}
  approximations : Array Approximation := #[]

/-- What a lowering gives on one run: its output; a refusal of a construct of the script that it
doesn't lower, with its rule, range and message; or its failure, with its text. -/
inductive LoweringOutcome where
  | ok (out : Lowered)
  | refused (rule : String) (range : StrataDDM.SourceRange) (message : String)
  | failed (message : String)

end

/-! ## The input -/

/-- What the lowering gets: the script's module that a clearance held, and the model modules, all
without admission's attributes. Only `LoweringInput.of` makes one. -/
structure LoweringInput where
  private mk ::
  script : Module Py.env Info
  /-- The model modules that reach the lowering. -/
  models : Array ModelModule

/-- The lowering's input for the clearance `c` and the model modules `ms`: the module that `c`
holds and the model modules, without admission's attributes. -/
def LoweringInput.of (c : CompEffects.Cleared) (ms : Array ModelModule) : Except String LoweringInput := do
  let script ← eraseAdmission c.module
  let models ← ms.mapM fun mm => do return { mm with module := ← eraseAdmission mm.module }
  return ⟨script, models⟩

/-- The modules of the lowering's input: the script's module, then the model modules. -/
def LoweringInput.modules (i : LoweringInput) : Array (Module Py.env Info) :=
  #[i.script] ++ i.models.map (·.module)

/-- A lowering: what it does on a run, or none when it isn't in this build, and its statement
`checksTags`. -/
structure Lowering where
  run : Option (LoweringInput → IO LoweringOutcome)
  /-- Whether this lowering checks each of the following, and fails a check where
  one doesn't hold. For a value that a model call returns, the check may rest on the premise
  answer-values; it assumes nothing else.
  - Each source that a comprehension or one of its `for` clauses loops over is a list.
  - The values that an operation reads or works on are the operands of `in`, `not in`, `+` and `not`,
    the operands of a comparison, the value of a truth test, the tuple that an unpacking reads, the
    object whose item is read and the key of that item, the object whose attribute is read, the object
    whose `get` method is called and the arguments of that call, and the argument of `len`. Each of
    them, every key, value and element at any depth of a tuple, list or dict that an operation
    compares, tests or hashes, and every stored key that a dict lookup compares, is exactly a str, int,
    bool, None, tuple, list or dict. On any other value, a float among them, the check fails.
  - Every value that an operation hashes is exactly a str, int, bool or None: the keys of a dict
    display and of a dict comprehension, the elements of a set comprehension, the key of an item read
    on a dict, the left operand of `in` on a dict, and the key that `get` looks up.
  - No value that the lowered program reads is a float: the lowering represents none.
  It lowers every operation as an inline fragment that tests its operands' type tags. -/
  checksTags : Bool := false

/-- The lowering of this build: none, and so no statement. -/
def noLowering : Lowering := { run := none, checksTags := false }

end -- public section

end StrataPython.Dyn.Verify
