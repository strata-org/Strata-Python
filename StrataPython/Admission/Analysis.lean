/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Basic
public import StrataPython.Admission.PyLateV0.Analyzer
public import StrataPython.Admission.PyLateV0.Emit

/-! # Running PyLate v0 for the admission pass

The admission pass decides some by-design rules from what PyLate v0's analysis of a module
finds. This file runs PyLate v0 on one module, by its own entry points (`Label.relabel`,
`lowerModule`, `runProgramDefault`), and returns its results in a structured form: no result
is read from a message string.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange)
open StrataPython (stmt expr arguments)

public section

/-- An obligation of PyLate v0's run: its kind, where it is, and its message. -/
structure PyLateObligation where
  kind : String
  range : SourceRange
  detail : String

/-- The obligation kinds that a later stage checks at the obligation's site, each with what it must
check there, or `none` when the kind marks a widening that needs no check. PyLate v0's results
stand under them. Every other kind is an assumption that no later stage checks: code that the run
skipped, a failure inside PyLate v0, a finding, or a kind not listed. -/
def checkableKinds : List (String × Option String) :=
  [("bounds", some "the index is within the sequence's length"),
   ("key-membership", some "the key is in the mapping"),
   ("maybe-unbound", some "the name is bound when it is read"),
   ("uninit-field", some "the field is set when it is read"),
   ("unpack-arity", some "the source has as many elements as there are targets"),
   ("type-error", some "the value satisfies the declared type"),
   ("param-annotation", some "the argument satisfies the parameter's annotation"),
   ("return-annotation", some "the returned value satisfies the return annotation"),
   ("iteration-keys", some "the dict's or set's keys don't change while the iterator is live"),
   ("mapping-constructor", some "the positional mapping's values satisfy the declared field types"),
   ("shape-contract", some "the positional mapping holds only declared keys"),
   ("init-conditional", none),
   ("default-arg", none)]

/-- The obligation kinds that assume what outside code passes a root function. PyLate v0 builds
each parameter, and each value inside one, as exactly its declared class (`param-exact-class`),
and gives each of them a location of its own, so that no two of them are the same object, also
inside one parameter (`param-alias`). No stage checks either. -/
def rootParameterKinds : List String :=
  ["param-exact-class", "param-alias"]

/-- Whether an obligation of `kind` assumes what outside code passes a root function
(`rootParameterKinds`). -/
def isRootParameterKind (kind : String) : Bool :=
  rootParameterKinds.contains kind

/-- Whether PyLate v0's results stand under an obligation of `kind`: a kind of `checkableKinds`, or
a policy abort (`abort:TypeError`), where a later stage must check that the site doesn't raise the
class. -/
def factsStandUnder (kind : String) : Bool :=
  checkableKinds.any (·.1 == kind) || kind.startsWith "abort:"

/-- A site of PyLate v0's run: its node, its kind (`call`, `getattr`, ...), and the join of its
value over all the run's call contexts. -/
structure PyLateSite where
  node : PyLateV0.NodeId
  kind : String
  value : PyLateV0.AbsVal

/-- What a finished run of PyLate v0 found besides its obligations, as structured data. -/
structure PyLateDetails where
  sites : Array PyLateSite := #[]
  /-- Each obligation's node, kind and message. -/
  obligations : Array (PyLateV0.NodeId × String × String) := #[]
  /-- Each class's run-time MRO. -/
  mros : Array (String × List String) := #[]
  /-- The functions that PyLate v0 also analyses from their parameter annotations alone. -/
  roots : Array String := #[]

/-- What PyLate v0 makes of one module. -/
inductive PyLateRun where
  /-- PyLate v0's reader refuses the module, with the rules it gives. -/
  | refused (rules : List String)
  /-- The run spent its budget, so its results don't hold, except the obligations of the parts
  that it finished before the budget ran out (`Actx.finishedObligations`): the module's statements
  as a whole, and each root function as a whole. Nothing of the part in which the budget ran out
  counts, the module's statements included. -/
  | outOfBudget (finished : List PyLateObligation)
  /-- The run finished: its obligations, the sites after which the run has no states (a
  guaranteed error, a name that is never bound, or a violated annotation), the functions it
  never analysed, and the statements that CPython may run but that have no state in the run
  (`stateless`). -/
  | ran (obligations : List PyLateObligation) (guaranteedErrors : List SourceRange)
      (unreached : List String) (stateless : List SourceRange) (details : PyLateDetails)

/-- The byte range, empty, at PyLate v0's line and byte column in `src`. -/
def rangeOf (src : PyLateV0.Label.Src) (line col : Nat) : SourceRange :=
  let start := (src.lineStarts[line - 1]?).getD 0 + col
  ⟨⟨start⟩, ⟨start⟩⟩

mutual
/-- The statements of `body` that CPython may run when it runs `body`, nested ones included. A
statement after a `return`, `raise`, `break` or `continue` of the same block never runs, so it is
left out. -/
def mayRun : List PyLateV0.Stmt → List PyLateV0.Pos
  | [] => []
  | s :: rest =>
    let here := s.pos :: mayRunInside s
    match s with
    | .ret .. | .raiseS .. | .brk .. | .cont .. => here
    | _ => here ++ mayRun rest

/-- The statements nested in `s` that CPython may run (`mayRun`). -/
def mayRunInside : PyLateV0.Stmt → List PyLateV0.Pos
  | .ifS _ _ thn els => mayRun thn ++ mayRun els
  | .whileS _ _ body orelse | .forS _ _ _ body orelse => mayRun body ++ mayRun orelse
  | .tryS _ body handlers orelse fin => mayRun body ++ mayRunHandlers handlers ++ mayRun orelse ++ mayRun fin
  | _ => []

/-- The statements of `handlers`' bodies that CPython may run (`mayRun`). -/
def mayRunHandlers : List PyLateV0.Handler → List PyLateV0.Pos
  | [] => []
  | .mk _ _ _ body :: rest => mayRun body ++ mayRunHandlers rest
end

/-- The statements of `program` that CPython may run if it runs the module and every function
and method body (`mayRun`): a stub's body, `...`, never runs. Statements that the lowering
makes up have no line and are left out. -/
def programStatements (program : PyLateV0.Program) : List PyLateV0.Pos :=
  let bodies := fun (fd : PyLateV0.FuncDef) => if fd.isStub then [] else mayRun fd.body
  let positions := mayRun (program.items.filterMap fun | .stmt s => some s | _ => none) ++
    program.items.flatMap fun
      | .fdef fd => bodies fd
      | .cdef c => c.methods.flatMap bodies
      | .stmt _ => []
  positions.filter (·.line != 0)

/-- Runs PyLate v0 on a module, given its statements and its source text. The run uses the
audit policy, under which an exception that the program may catch is modelled, or stands as an
obligation that a later stage checks, e.g. `uninit-field` for the AttributeError of a field that
`__init__` may not set. The obligations include the
kinds that PyLate v0's log derives from its sites: `deferred-dispatch` for a site whose target
is unknown. The run keeps its point states only with `keepStates` (`Actx.keepStates`): the
results read only which points have a state, and the sites' values. -/
def runPyLate (source : String) (stmts : Array (stmt SourceRange))
    (keepStates : Bool := false) : PyLateRun :=
  let src := PyLateV0.Label.Src.of source
  let body := PyLateV0.Label.relabel src stmts
  match PyLateV0.lowerModule body with
  | .err violations => .refused (violations.toList.map (·.rule)).eraseDups
  | .ok program =>
    let (_, ctx) := (PyLateV0.RuleDriven.runProgramDefault program).run
      { policy := PyLateV0.Policy.audit, keepStates }
    if ctx.budgetSpent then
      .outOfBudget ((ctx.obligations.take ctx.finishedObligations).map fun o =>
        { kind := o.kind, range := rangeOf src o.line o.col, detail := o.detail })
    else
      let derived := ctx.residuals.filterMap fun (_, r) =>
        if PyLateV0.residStatus r == "UNKNOWN" && PyLateV0.isDispatchSite r then
          some { kind := "deferred-dispatch", range := rangeOf src r.line r.col,
                 detail := s!"{r.kind} {r.desc}" }
        else none
      let obligations := ctx.obligations.map (fun o =>
        { kind := o.kind, range := rangeOf src o.line o.col, detail := o.detail }) ++ derived
      -- A site with errors but no normal case is one where an error is guaranteed, also in only
      -- one call context: PyLate v0 continues from no state after it there, while the other
      -- contexts may reach the statements after it. A site that an expression's evaluation
      -- finished also counts when no evaluation in the context finished normally, e.g. a builtin
      -- call that recorded its dispatch row and then failed on an argument. A root function's
      -- entry records no case, so its errors are only possible ones.
      let guaranteed := ctx.residuals.filterMap fun (_, r) =>
        let inSomeContext := r.slices.any fun slice =>
          (slice.cases.isEmpty || (slice.evaluated && !slice.normal)) && !slice.errors.isEmpty
        if r.kind != "contract" && !r.cases.any (·.2 == "deferred") &&
            (PyLateV0.residStatus r == "MUST_RAISE" || inSomeContext) then
          some (rangeOf src r.line r.col)
        else none
      -- After these, the run continues from no state, so what follows is vacuously fine.
      let unbound := obligations.filterMap fun o =>
        if ["definitely-unbound", "param-annotation-violated", "return-annotation-violated"].contains o.kind
        then some o.range else none
      let details : PyLateDetails := {
        sites := ctx.residuals.toArray.map fun (node, r) =>
          { node, kind := r.kind, value := r.slices.foldl (·.join ·.result) r.result }
        obligations := ctx.obligations.toArray.map fun o => (o.node, o.kind, o.detail)
        mros := ctx.classes.toArray.map fun (n, ci) => (n, PyLateV0.runtimeMro ci)
        -- As `runProgramDefault` picks them: the top-level functions whose parameters are all
        -- annotated.
        roots := (program.items.filterMap fun
          | .fdef fd => if fd.params.all (·.ann.isSome) then some fd.name else none
          | _ => none).toArray }
      -- PyLate v0 records a state at each statement it runs. One that it never runs, but that
      -- CPython may run, means that PyLate v0 found reachable code dead.
      let reached : Std.HashSet PyLateV0.NodeId := ctx.states.fold (init := {}) fun acc addr _ =>
        match addr.point with
        | .node id => acc.insert id
        | .join .. => acc
      let stateless := (programStatements program).filterMap fun p =>
        if reached.contains p.id then none else some (rangeOf src p.line p.col)
      .ran obligations (guaranteed ++ unbound) (PyLateV0.unreached ctx) stateless details


/-! ## Parameter defaults

PyLate v0 builds a root function's parameters from their annotations, as it reads them, and
ignores their defaults. So a call that takes a default that isn't one of those values gets wrong
facts: with `def f(x: bool = "a")`, `f()` gets the fact that `x * 2` is an int, where CPython
gives the str `"aa"`. -/

/-- The constant that PyLate v0's reader makes of a default: a constant, or a negative int or
float (`lowerParams`); `none` for anything else, also for a constant that it has no constant for,
e.g. `...`. Whether the default is a constant at all is `isConstantDefault`. -/
def defaultConst? : PyLateV0.PyExpr → Option PyLateV0.Const
  | .Constant _ v _ => PyLateV0.constOf v
  | .UnaryOp _ (.USub _) (.Constant _ (.ConPos _ n) _) => some (.cint (-(n.val : Int)))
  | .UnaryOp _ (.USub _) (.Constant _ (.ConFloat _ f) _) => some (.cfloat s!"-{f.val}")
  | _ => none

/-- Whether a default is one that PyLate v0's reader admits: a constant, or `-` applied to a
positive int or a float. Every other default makes the reader refuse the module
(`nonliteral-default`), so that no analysis-based rule is checked and no hint is given. -/
def isConstantDefault : expr SourceRange → Bool
  | .Constant .. => true
  | .UnaryOp _ (.USub _) (.Constant _ (.ConPos ..) _) => true
  | .UnaryOp _ (.USub _) (.Constant _ (.ConFloat ..) _) => true
  | _ => false

/-- The tag of the value of the constant `c`. -/
def constTag : PyLateV0.Const → PyLateV0.Tag
  | .cint _ => .tint
  | .cbool _ => .tbool
  | .cfloat _ => .tfloat
  | .cstr _ => .tstr
  | .cnone => .tnone

/-- Whether PyLate v0 builds a value that may be the constant `c` for a parameter whose
annotation it reads as `a` (`materializeAnn`): any value for `Any` or a name that it doesn't
know; a value of the annotation's tags (`annAtomTags`) for a builtin's name; `c` among a
`Literal`'s values; a member of a union. A class of the module (`classes`), a container, and a
generic hold no constant. `fuel` bounds the nesting; running out gives `false`. -/
def defaultFits (classes : Std.HashSet String) (c : PyLateV0.Const) : Nat → PyLateV0.Ann → Bool
  | 0, _ => false
  | _ + 1, .any => true
  | fuel + 1, .required a | fuel + 1, .notRequired a | fuel + 1, .readOnly a =>
    defaultFits classes c fuel a
  | fuel + 1, .union members => members.any (defaultFits classes c fuel)
  | _ + 1, .literal values => values.contains c
  | _ + 1, .generic .. => false
  | _ + 1, .atom n =>
    -- A container's tags are those that `annAtomTags` gives it.
    let containers : List PyLateV0.Tag := [.tlist, .tdict, .tset, .ttuple]
    if classes.contains n then false
    else match PyLateV0.annAtomTags {} n with
      | some tags => !tags.any containers.contains && tags.contains (constTag c)
      | none => true

/-- The rejections of a parameter's constant default that isn't a value that PyLate v0 builds
for the parameter's annotation, as it reads the annotation (`defaultFits`), in the module of
statements `stmts` and nodes `ns`. A default that the reader refuses (`isConstantDefault`) is
left alone: the reader then refuses the module, which leaves every analysis-based rule
unchecked. A parameter without an annotation gets any value. -/
def checkDefaults (m : String) (stmts : Array (stmt SourceRange)) (ns : Array Node) :
    Array Rejection :=
  let classes : Std.HashSet String := stmts.foldl (fun s st => match st with
    | .ClassDef _ n .. => s.insert n.val
    | _ => s) {}
  let src := PyLateV0.Label.Src.of ""
  ns.flatMap fun n =>
    let args? : Option (arguments SourceRange) := match n with
      | .stmt (.FunctionDef _ _ args ..) | .stmt (.AsyncFunctionDef _ _ args ..) => some args
      | _ => none
    match args? with
    | none => #[]
    | some (.mk_arguments _ posonly pos _ kwonly kwDefaults _ defaults) =>
      let params := posonly.val ++ pos.val
      let paired := (params.extract (params.size - defaults.val.size) params.size).zip defaults.val ++
        (kwonly.val.zip kwDefaults.val).filterMap fun
          | (a, .some_expr _ d) => some (a, d)
          | (_, .missing_expr _) => none
      paired.filterMap fun (.mk_arg _ x ann _, d) =>
        match ann.val with
        | some a =>
          if !isConstantDefault d then none
          else
            let read := PyLateV0.parseAnn (PyLateV0.Label.ofExpr src PyLateV0.NodeId.root a)
            -- A constant that the reader has no constant for, e.g. `...`, is left to other rules:
            -- `value-constant` rejects `bytes` and complex constants.
            match defaultConst? (PyLateV0.Label.ofExpr src PyLateV0.NodeId.root d) with
            | none => none
            | some c =>
            if defaultFits classes c 64 read then none
            else
              let why := match read with
                | .literal _ => "isn't one of the values of its Literal"
                | _ => "isn't a value that PyLate v0 builds for its annotation"
              let message := s!"the default of {x.val}, which {why}"
              some ({ rule := .defaultAnnotation, module := m, range := d.ann, message } : Rejection)
        | none => none

end

end StrataPython.Admission
