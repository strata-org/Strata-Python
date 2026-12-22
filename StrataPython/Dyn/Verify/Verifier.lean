/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Lowering
public import StrataDyn.Verify.Symexec
public import StrataDyn.Verify.CoreResults

set_option autoImplicit false

/-!
# From the lowering's Core program to the run's results

`verify` runs Strata's symbolic execution once on the lowering's Core program (`Lowering.lean`,
`Symexec.run`), and gives one obligation per result of Strata's, with its verdict
(`Symexec.verdict`), its property and its site. The label of a result says what it checks
(`classOf`): a callee's `requires` at a call, by Strata's call-elimination label; a checked `ensures`
of a Core procedure of the lowering's records; an assertion, with the lowering's record of it; or
none of these, which counts as one of PyHard's own checks. Strata's own checks are of the last kind,
e.g. the checks of a loop's invariant that Strata's loop cut creates, so a script's loop invariant
that fails is reported as one of PyHard's own checks. The lowering's
records give each obligation its provenance, which the findings read.
-/

namespace StrataPython.Dyn.Verify

open Strata.Dyn Strata.Dyn.Verify StrataPython.Dyn StrataDDM

public section

@[expose] section

/-- What a result is, by its label: a callee's `requires` at a call, a checked `ensures`, an
assertion of a body, or none of these. -/
inductive ResultClass where
  | requires (callee : Callee) (clause : CoreClause) (position : Nat)
  | ensures (function : Callee) (clause : CoreClause) (position : Nat)
  | assert (r : AssertRecord)
  | unknown

/-- The clauses of the lowering's procedures, by their Core labels: the callee and the clause's
position, for its `requires` and for its `ensures`. -/
def clauseTables (low : Lowered) :
    Std.HashMap String (Callee × CoreClause × Nat) × Std.HashMap String (Callee × CoreClause × Nat) :=
  low.procedures.fold (fun (rq, en) callee cp =>
    (cp.requires.zipIdx.foldl (fun m (c, i) => m.insert c.label (callee, c, i)) rq,
     cp.ensures.zipIdx.foldl (fun m (c, i) => m.insert c.label (callee, c, i)) en)) ({}, {})

/-! ## The functions of the modules -/

/-- The name of the Dyn function `c`. -/
def calleeName (c : Callee) : Name := PySpec.qualified c.module [c.function]

/-- The functions of the modules `ms`, by module and name, built once.  A module is keyed by its
dotted name (`Build.nameText`), the string in a callee's `module`.  Each module that reaches the
verifier is named by a module string split at each `.` (`PyTranslate.moduleNameOf`,
`PySpec.dottedName`), and its dotted name gives that string back, so different module names give
different keys. -/
def funcTable (ms : Array (Module Py.env Info)) : Std.HashMap (String × Name) (Func Py.env Info) :=
  ms.foldl (fun t m => m.raw.funcs.foldl (fun t f => t.insert (Build.nameText m.raw.name, f.name) f) t) {}

/-- The Dyn function `c` in the table `t` (`funcTable`), if a module has it. -/
def findFunc (t : Std.HashMap (String × Name) (Func Py.env Info)) (c : Callee) : Option (Func Py.env Info) :=
  t.get? (c.module, calleeName c)

/-! ## The run -/

/-- The settings of the verifier side: the solver, the run's folder for the query files, the time
limit of each query in seconds, and the run's deadline on the monotonic clock in milliseconds. -/
structure VerifySettings where
  solver : String
  dir : System.FilePath
  seconds : Nat
  deadline : Nat

/-- What the verifier side gives the run: the obligations, a stage that didn't finish, and, for the
report only, each obligation's provenance. -/
structure Verified where
  obligations : Array Obligation := #[]
  incomplete : Option Incomplete := none
  provenance : Provenances := {}

/-- The class of result `r`, by its label: a callee's `requires` at a call, a checked `ensures`, an
assertion with its record, or `unknown` when the label matches none of these. -/
def classOf (rq en : Std.HashMap String (Callee × CoreClause × Nat)) (low : Lowered) (r : Core.VCResult) :
    ResultClass :=
  let l := r.obligation.label
  match (requiresLabelOf l).bind (rq[·]?) with
  | some (c, cl, i) => .requires c cl i
  | none => match en[l]?, low.asserts[l]? with
    | some (c, cl, i), _ => .ensures c cl i
    | none, some a => .assert a
    | none, none => .unknown

/-- The obligations of Strata's results `classes`, each with its class, in their order, and each
obligation's provenance; `tagOf c ensures i` is the property of callee `c`'s `i`-th checked `requires`
(or `ensures`). An obligation's id is its result's label as Strata gives it. -/
def obligationsOf (tagOf : Callee → Bool → Nat → Option String) (classes : Array (Core.VCResult × ResultClass)) :
    Array Obligation × Provenances :=
  classes.foldl (init := ((#[] : Array Obligation), ({} : Provenances))) fun (obligations, provenance) (r, c) =>
    let id := r.obligation.label
    let site := siteOfMd r.obligation.metadata
    let verdict := Symexec.verdict r
    match c with
    | .requires callee cl i =>
      (obligations.push { id, kind := .precondition, verdict, property := tagOf callee false i, site },
       provenance.insert id (.requires callee { position := i, site := cl.site }))
    | .ensures fn cl i =>
      (obligations.push { id, kind := .postcondition, verdict, property := tagOf fn true i, site },
       provenance.insert id (.ensures fn { position := i, site := cl.site }))
    | .assert a =>
      (obligations.push { id, kind := a.provenance.kind, verdict, property := a.property, site },
       provenance.insert id a.provenance)
    | .unknown => (obligations.push { id, kind := .fault, verdict, site }, provenance)

/-- The verifier side of a run, under the profile `p`, on the lowering's output `low` for `input`:
one run of Strata's symbolic execution, and the obligations that its results give. A clause's
property is its tag in its model (`Profile.clauseProperty`). -/
def verify (s : VerifySettings) (p : Profile) (input : LoweringInput) (low : Lowered) : IO Verified := do
  let settings : Symexec.Settings :=
    { solver := s.solver, vcDir := s.dir / "vc", timeoutSeconds := s.seconds, deadline := some s.deadline }
  let results ← match ← Symexec.run low.program settings with
    | .ok r => pure r
    | .error e => return { incomplete := some (Symexec.incompleteOf e) }
  let (rq, en) := clauseTables low
  let classes := results.map fun r => (r, classOf rq en low r)
  let funcs := funcTable input.modules
  let tagOf (c : Callee) (ensures : Bool) (i : Nat) : Option String := (findFunc funcs c).bind fun fn =>
    let cs := (if ensures then fn.contract.ensures else fn.contract.requires).filter (!·.free)
    let origin : Option ModuleOrigin := (input.models.find? (·.name == c.module)).map (·.origin)
    (cs[i]?).bind fun cl => p.clauseProperty origin (cl.message.getD "")
  let (obligations, provenance) := obligationsOf tagOf classes
  return { obligations, provenance }

end

end -- public section

end StrataPython.Dyn.Verify
