/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDynTest.Lower.ToyEnv
public import StrataDyn.Lower.Exec
public import StrataDyn.Lower.Audit
public import StrataDyn.DDMRead
public import StrataDyn.Exec.Run
public import Strata.Languages.Core.DDMTransform.ASTtoCST
public import Strata.Languages.Core.DDMTransform.Translate
public import StrataDDM.Elab
public import StrataDDM.BuiltinDialects.Init
public import Strata.Languages.Core
import StrataDyn.Env.WF
import all StrataDyn.Core.Vocab
import all StrataDyn.Lower.Convert
import all StrataDyn.Lower.Stage

set_option autoImplicit false

/-!
# Converting and running hand-written toys

The conversion's tests write each module over `CoreToy` (`StrataDynTest/Lower/ToyEnv.lean`) in
the form the stages before the conversion leave it: demoted, its heap threaded.  These helpers
read one, decide its boundary and convert it (`Lower.toCore`), print the Core program and read
it back with Core's parser, and run a function of it twice on the same inputs: the module on
Dyn's engine, over the target's rules, and its procedure on Core's interpreter
(`Convert.Exec.run`).  Both runs are *seen* the same way, so a test compares what each did:
return an integer, fail an assertion of a kind, run out of fuel, or stop otherwise.
-/

namespace Strata.Dyn.ToyCore

open Strata.Dyn.Exec
open Strata.Dyn.LowerTest

public section

/-- The name with the components `parts`. -/
def nm (parts : List String) : Name := parts.foldl .str .base

/-- What a run of either side is seen to do. -/
inductive Seen where
  | returned (value : Int)
  /-- An assertion of this kind failed: its word, `fault` say. -/
  | failed (kind : String)
  /-- An assumption did not hold: the path is infeasible. -/
  | blocked
  | exhausted
  | other (what : String)
  /-- The check of the loop invariant labelled `label` failed: a run of the converted procedure,
  the specification's monitor, stops there, where Dyn's engine skips the invariant. -/
  | stopped (label : String)
  deriving BEq

instance : ToString Seen where
  toString
    | .returned n => s!"returned {n}"
    | .failed kind => s!"failed {kind}"
    | .stopped label => s!"stopped at the invariant {label}"
    | .blocked => "blocked"
    | .exhausted => "exhausted"
    | .other what => s!"other: {what}"

/-- The kind of the assertion a Dyn failure is: the one in the message of a failed assertion,
`core.assert: false condition (kind)`; any other failure of a rule, a guarded selector on
another constructor, a sequence read out of range or `unreachable`, is what Core asserts under
the kind `fault`. -/
private def dynKind (msg : String) : String :=
  match msg.splitOn "core.assert: false condition (" with
  | [_, rest] => (rest.splitOn ")").headD ""
  | _ => Core.AssertKind.fault.word

/-- A run of the module on Dyn's engine, seen. -/
def seenDyn (out : Outcome CoreToySem.model) : Seen :=
  match out.result with
  | .fault (.failure msg) => .failed (dynKind msg)
  | .fault .outOfFuel => .exhausted
  | .fault (.blocked _) => .blocked
  | .fault f => .other (repr f).pretty
  | .ok _ => match out.read? Int with
    | some n => .returned n
    | none => .other "a result that is not an integer"

/-- A run of the converted procedure, seen: a failed check of a loop invariant by the check's
label, which says where it is (`Convert.Exec.invariantCheck`); another failed assertion by the
word its label within its procedure starts with. -/
def seenCore : Convert.Exec.Result → Seen
  | .returned (.const _ (.intConst n)) _ => .returned n
  | .returned e _ => .other s!"returned {Std.format e}"
  | .assertionFailed label =>
    if label.startsWith "invariant " then .stopped (label.drop "invariant ".length).toString
    else .failed (String.ofList
      (((Convert.withinProcedure label).getD label).toList.takeWhile Char.isAlpha))
  | .blocked _ => .blocked
  | .exhausted => .exhausted
  | .halted why => .other why

/-- An input of either side. -/
inductive Input where
  | int (n : Int)
  | bool (b : Bool)
  | value (v : CoreToy.Value.Val)

instance : Coe Int Input := ⟨.int⟩

/-- `i` as Core writes it: an integer literal, or the adapter's constructor applied. -/
def Input.core : Input → Core.Expression.Expr
  | .int n => .intConst Convert.execLoc n
  | .bool b => .boolConst Convert.execLoc b
  | .value (.integer n) =>
    .app Convert.execLoc (.op Convert.execLoc ⟨CoreTypes.constructorName (nm ["core", "integer"]), ()⟩ none)
      (.intConst Convert.execLoc n)
  | .value .exceptional => .op Convert.execLoc ⟨CoreTypes.constructorName (nm ["core", "exceptional"]), ()⟩ none
  | .value .unit => .op Convert.execLoc ⟨CoreTypes.constructorName (nm ["core", "unit"]), ()⟩ none

/-- `i` as Dyn's engine takes it. -/
def Input.dyn : Input → Dyn CoreToySem.model.at.interp
  | .int n => CoreToySem.model.arg n Run
  | .bool b => CoreToySem.model.arg b Run
  | .value v => CoreToySem.model.arg v Run

/-- The module `text`, read over `CoreToy`, or the reader's error. -/
def read (text : String) : IO (Except String (Module CoreToy.env Info)) := do
  return (← Module.read CoreToy.env text "toy.dyn").mapError toString

/-- The name of the value printed `%text`, `stem.k`. -/
def valueNamed (text : String) : Name :=
  match text.splitOn "." with
  | [stem, k] => .num (.str .base stem) k.toNat!
  | _ => .str .base text

/-- `m` with the loop invariant whose result is printed `v` stated by `s`, for each `(v, s)` of
`suppliers`, and every other by the source: what only the chain's builders of invariants do
(`Core.Supplied`), which this test reaches by importing the vocabulary whole. -/
def supplied (suppliers : List (String × Core.Supplier)) (m : Module CoreToy.env Info) :
    Except String (Module CoreToy.env (Core.Supplied Info)) :=
  let raw := m.raw.map Core.Supplied.source
  let mark (fn : Func CoreToy.env (Core.Supplied Info)) :
      Instruction CoreToy.env (Core.Supplied Info) → Instruction CoreToy.env (Core.Supplied Info)
    | i@(.apply info d r typeArgs args succs regions) =>
      match suppliers.find? (fun (v, _) => fn.names[d.id.id]? == some (valueNamed v)) with
      | some (_, supplier) =>
        if i.isLoopInvariant then .apply { info with supplier } d r typeArgs args succs regions
        else i
      | none => i
    | i => i
  let funcs := raw.funcs.map fun fn =>
    { fn with blocks := fn.blocks.map fun b => { b with instrs := b.instrs.map (mark fn) } }
  ({ raw with funcs } : Module.Raw CoreToy.env (Core.Supplied Info)).check.mapError
    fun names => s!"not well formed: {names.map (·.escaped)}"

/-- `m` with every annotation the source's (`Core.Supplied.source`): a module written by hand, as
the chain's stages are from the loop-head pass on. -/
def sourced {env : Env Unit} [base ≼ env] {α : Type} (m : Module env α) :
    Except String (Module env (Core.Supplied α)) :=
  (m.raw.map Core.Supplied.source).check.mapError fun names => s!"not well formed: {names.map (·.escaped)}"

/-- The conversion `r`, its statements table checked against its program as the chain's end
checks its own (`Lower.Audit.check`), or why not, as text. -/
def audited {ε α : Type} [ToString ε] (r : Except ε (Converted α)) : Except String (Converted α) := do
  let c ← r.mapError toString
  (Lower.Audit.check c.program c.statements).mapError toString
  return c

/-- That each assumption of the conversion `c` on the lowering's word is a gap's or names a
premise (`Lower.Audit.checkPremises`), or why not, as text: what the tests of the chain's stages
check of what it emits. -/
def premises {α : Type} (c : Converted α) : Except String Unit :=
  (Lower.Audit.checkPremises c.program c.statements).mapError toString

/-- The conversion `r`, audited (`audited`), its premises checked (`premises`). -/
def premised {ε α : Type} [ToString ε] (r : Except ε (Converted α)) : Except String (Converted α) := do
  let c ← audited r
  premises c
  return c

/-- The module `m` as a Core program, its boundary decided (`DemotedUnder`, then
`Lower.toCore`, or `Lower.toCoreSupplied` with the loop invariants `suppliers` names stated as it
says), its statements table checked against it as the chain's end checks its own
(`Lower.Audit.check`), or why not; for verification only if `approximate`, on a stage that
declares that its functions count their depth if `countsDepth`. -/
def toCore (m : Module CoreToy.env Info) (onlyUsedTypes : Bool := true)
    (definable : Name → Bool := fun _ => false) (approximate : Bool := false)
    (suppliers : List (String × Core.Supplier) := []) (countsDepth : Bool := false) :
    Except String (Converted Info) :=
  audited <|
  if suppliers.isEmpty then
    if h : DemotedUnder Core.keepsRegions m.raw then
      (Lower.toCore { module := m, shape := h, approximate, countsDepth } onlyUsedTypes
        definable).mapError toString
    else .error "the module is not demoted"
  else do
    let m ← supplied suppliers m
    if h : DemotedUnder Core.keepsRegions m.raw then
      (Lower.toCoreSupplied { module := m, shape := h, approximate, countsDepth } onlyUsedTypes
        definable).mapError toString
    else .error "the module is not demoted"

/-- Whether a function is one of the toy's `names`. -/
def offered (names : List String) (f : Name) : Bool := names.any (nm ["toy", ·] == f)

/-- What the conversion refuses the module `text` for, if it reads and converts. -/
def refusal (text : String) (definable : List String := []) : IO (Option Convert.Reason) := do
  let .ok m ← read text | return none
  if h : DemotedUnder Core.keepsRegions m.raw then
    match Lower.toCore (.first m h)
        (definable := offered definable) with
    | .error e => return some e.reason
    | .ok _ => return none
  else return none

/-- The Core program `text`, printed by Core's printer, parsed back and translated, or the
first error. -/
def reparse (text : String) : IO (Except String Core.Program) := do
  let header := "program Core;\n\n"
  let body := if text.startsWith header then (text.drop header.length).toString else text
  let dialects := StrataDDM.Elab.LoadedDialects.ofDialects! #[StrataDDM.initDialect, Strata.Core]
  let input := StrataDDM.Parser.stringInputContext ⟨"toy"⟩ body
  try
    let parsed ← StrataDDM.Elab.parseStrataProgramFromDialect dialects "Core" input
    let (program, errs) := Strata.TransM.run default (Strata.translateProgram parsed)
    if errs.isEmpty then return .ok program else return .error s!"translation: {errs}"
  catch e => return .error (toString e)

/-- Whether the printed program reads back and prints the same. -/
def roundTrip (program : Core.Program) : IO String := do
  let printed := toString program
  match ← reparse printed with
  | .ok p => return if toString p == printed then "same text" else "different text"
  | .error e =>
    let lines := ((e.splitOn "\n").map (·.trimAscii.toString)).filter (· ≠ "")
    return " ".intercalate lines

/-- The labels of each procedure of `p` that another statement it can raise or state has too:
its commands' assertions and assumptions, its own clauses, and every `requires` clause of the
program, which a call raises in the caller's run under the callee's label. -/
def repeatedLabels (p : Core.Program) : List (String × String) :=
  let procs := p.decls.filterMap fun
    | .proc proc _ => some proc
    | _ => none
  procs.flatMap fun proc =>
    let labels : List String := match proc.body with
      | .cfg g _ => g.blocks.flatMap fun (_, b) => b.cmds.filterMap fun
        | .cmd (.assert l _ _) | .cmd (.assume l _ _) => some l
        | _ => none
      | .structured .. | .abstract => []
    let others := (procs.filter (·.header.name.name != proc.header.name.name)).flatMap
      (·.spec.preconditions.map (·.1))
    let all := labels ++ (proc.spec.preconditions ++ proc.spec.postconditions).map (·.1) ++ others
    (all.eraseDups.filter fun l => (all.filter (· == l)).length > 1).map
      (proc.header.name.name, ·)

/-- The rows of `c`'s table that assert, as a command or a precondition, whose label no public map
of its function's sites gives (`Convert.pointLabel` at a point and a kind, `exitLabel` at a clause
and a block, `requiresLabel` at a clause), each as its procedure and label: none, if every
assertion's label is a map's. -/
def offMaps (m : Module CoreToy.env Info) (c : Converted Info) : List String :=
  let fns := m.raw.funcs.toList
  let candidates (fn : Func CoreToy.env Info) : List String :=
    (fn.blocks.toList.flatMap fun b => (List.range (b.instrs.size + 1)).flatMap fun k =>
        Core.AssertKind.all.filterMap (Convert.pointLabel fn ⟨b.label, k⟩)) ++
      ((List.range fn.contract.ensures.size).flatMap fun k =>
        fn.blocks.toList.filterMap fun b => Convert.exitLabel fn k b.label) ++
      (List.range fn.contract.requires.size).filterMap (Convert.requiresLabel fn)
  c.statements.toList.filterMap fun st =>
    let asserting := match st.place, st.role with
      | .command, .asserts _ | .precondition, _ => true
      | _, _ => false
    let mapped := (fns.find? (Convert.procedureName ·.name == st.procedure)).any
      fun fn => (candidates fn).contains st.label
    if asserting && !mapped then some s!"{st.procedure} {st.label}" else none

/-- The assertions and assumptions of `p` as text, sorted: by procedure and label, each with
whether it asserts; its commands, its specifications' clauses, and its functions'
preconditions, which have no label and stand under the function's name. -/
def programStatements (p : Core.Program) : List String :=
  let all := p.decls.flatMap fun
    | .proc proc _ =>
      let name := proc.header.name.name
      let cmds := match proc.body with
        | .cfg g _ => g.blocks.flatMap fun (_, b) =>
          (b.md.loopInvariantValues.map fun _ => s!"{name} invariant asserts") ++
            b.cmds.filterMap fun
              | .cmd (.assert l _ _) => some s!"{name} {l} asserts"
              | .cmd (.assume l _ _) => some s!"{name} {l} assumes"
              | _ => none
        | .structured .. | .abstract => []
      cmds ++ (proc.spec.preconditions ++ proc.spec.postconditions).map fun (l, check) =>
        s!"{name} {l} {match check.attr with | .Free => "assumes" | _ => "asserts"}"
    | .func f _ => f.preconditions.map fun _ => s!"{f.name.name} {f.name.name} asserts"
    | _ => []
  all.mergeSort (· ≤ ·)

/-- The statements of `c` that are commands, clauses or loop invariants, as
`programStatements` writes them.  A path condition is no item of the program, and is pinned by
the goldens that print the table. -/
def tableStatements {α : Type} (c : Converted α) : List String :=
  let inProgram (s : Convert.Statement α) : Bool := match s.place with
    | .pathCondition _ | .definition => false
    | _ => true
  let all := (c.statements.filter inProgram).toList.map fun s => match s.place with
    | .invariant _ => s!"{s.procedure} invariant asserts"
    | _ =>
      let does := match s.role with
        | .asserts _ => "asserts"
        | .assumes _ | .marks => "assumes"
        | .receipt _ => "receipt"
      s!"{s.procedure} {s.label} {does}"
  all.mergeSort (· ≤ ·)

/-- The start of the line of `text` where `info`'s range starts. -/
def originText (text : String) (info : Info) : String :=
  (String.ofList ((text.toList.drop info.range.start.byteIdx).takeWhile (· != '\n'))).trimAscii.toString

/-- Where a statement is, in words. -/
def placeText : Convert.Place → String
  | .command => "command"
  | .precondition => "precondition"
  | .postcondition => "postcondition"
  | .definition => "definition"
  | .invariant supplier => s!"invariant of {supplier.word}"
  | .pathCondition within => s!"path condition in the {placeText within}"

/-- Read `text`, convert it, and print each statement of its program: the procedure, the label,
what it does and where, and the line it came from. -/
def statements (text : String) (definable : List String := [])
    (suppliers : List (String × Core.Supplier) := []) : IO Unit := do
  match ← read text with
  | .error e => IO.println e
  | .ok m =>
    match toCore m (definable := offered definable) (suppliers := suppliers) with
    | .error e => IO.println e
    | .ok c =>
      for s in c.statements do
        let role := match s.role with
          | .asserts kind => s!"asserts {kind.word}"
          | .assumes why => s!"assumes {why.word}"
          | .marks => "marks the call of a model"
          | .receipt why => s!"receipt of {why.word}"
        let place := placeText s.place
        IO.println s!"{s.procedure} [{s.label}] {role}, {place}: {originText text s.origin}"

/-- Run the function `f` of the module and of its conversion `c` on `inputs`, and print what each
did, and whether they agree; or that Core's run, the specification's monitor, stopped at a loop
invariant, which Dyn's engine skips (`Seen.stopped`). -/
def runBoth {β : Type} (m : Module CoreToy.env β) (c : Converted Info) (f : String) (inputs : Array Input)
    (oracle : Nat → Nat := fun _ => 0) : IO Unit := do
  let dyn : Seen := match prepare CoreToySem.model m (nm ["toy", f]) with
    | .error e => .other s!"does not prepare: {repr e}"
    | .ok ⟨_, wf, index⟩ => seenDyn (runPrepared wf index (inputs.map (·.dyn)) 10000 oracle)
  let core : Seen := match Convert.Exec.run c (nm ["toy", f]) (inputs.toList.map (·.core))
      (oracle := oracle) with
    | .ok r => seenCore r
    | .error e => .other e
  let shown := ", ".intercalate (inputs.toList.map fun i => toString (Std.format i.core))
  -- A stop at an invariant is no agreement: the golden that shows it pins its label.
  let agree := dyn == core || core matches .stopped _
  IO.println s!"{f}({shown}): dyn {dyn}, core {core}{if agree then "" else " DIFFER"}"

/-- Read `text`, convert it, print the Core program, its round trip and any label repeated in a
procedure, and run each `(f, inputs)` of `runs` on both sides; on a stage that declares that its
functions count their depth if `countsDepth`. -/
def check (text : String) (runs : List (String × Array Input) := [])
    (definable : List String := []) (onlyUsedTypes : Bool := true)
    (suppliers : List (String × Core.Supplier) := []) (countsDepth : Bool := false) : IO Unit := do
  match ← read text with
  | .error e => IO.println e
  | .ok m =>
    match toCore m onlyUsedTypes (offered definable) (suppliers := suppliers)
        (countsDepth := countsDepth) with
    | .error e => IO.println e
    | .ok c =>
      IO.println (toString c.program)
      IO.println s!"round trip: {← roundTrip c.program}"
      let repeated := repeatedLabels c.program
      unless repeated.isEmpty do IO.println s!"repeated labels: {repeated}"
      unless tableStatements c == programStatements c.program do
        IO.println s!"statements differ: table {tableStatements c}, program {programStatements c.program}"
      let off := offMaps m c
      unless off.isEmpty do IO.println s!"labels off the maps: {off}"
      for (f, inputs) in runs do runBoth m c f inputs

end

end Strata.Dyn.ToyCore
