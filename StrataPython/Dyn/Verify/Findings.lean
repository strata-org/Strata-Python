/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Runtime
public import StrataPython.AstWalk
public import StrataPython.Specs.Decls

set_option autoImplicit false

/-!
# A report's findings: their checks, ids and hints

A report lists one finding per obligation that wasn't proved (`Context.notProved` in
`Report.lean`). This file describes each one (`Inputs.describe`), from inputs that only
`Inputs.make` builds, together with what the script's tree gives them:
- its check (`Check`), in the order of `Check.rank`: "gap", "call-may-raise", "may-raise",
  "key-read", "requires", "write", "ensures", "fault". The check comes from the obligation's kind,
  refined by the lowering's provenance of the obligation (`Provenance`), a map by the verifier's
  label that no field of `RunResult` holds. A provenance that names another kind than the
  obligation's is ignored, so that a finding's check never contradicts the kind that the decision
  and the counts read. A `requires` is "write" when its property has the shape `deny` with the
  check name "write";
- its id's prefix, `<property or check>/<function>/<site>`: the property's report id, or the
  check when the finding has no property; the innermost def of the script whose range holds the
  finding's range, or `<module>`; and the site: the display name of the model function that the
  check names (its name when the profile gives it none), "requires" or "ensures" for a clause of a
  function of the script, and the source text at the finding's range otherwise. The report numbers
  equal prefixes in its order;
- its fields: the check, the operation (for an operation of the generated module) or the
  function that the check names, the key of a key read, the clause's source text in its model (for
  "requires" and "ensures", when the provenance gives the clause's range), and a hint.

A hint comes only from lookups in the models and the command's report entries, and decides
nothing: "may-raise" (what the operation's raising exit raises) at a call that may raise;
"one-page" at a `requires` of a read function whose property has the shape `requires`;
"access-level" at a "write" check of an operation with an action (a denied operation gives none);
and "optional" or "not-declared" at a key read.

The key reads' hints come from a resolution of the script's names (`treeFacts`): a name resolves
when the scope that binds it, by Python's rules, binds it exactly once, by `x = E` or by
`for x in E` (in a statement or in a comprehension's `for` clause), where E is a call that a
record of the runtime's command names, a resolved name, or `y["K"]` or `y.get("K", ...)` of a
resolved `y`. A name that any scope declares `global` or `nonlocal` never resolves. Each binding
is resolved at most once, by a work list, so the resolution is linear in the tree. The TypedDicts
come from PySpec's signatures of the generated module.

Nothing here is an input of the decision: `Outcome.of` and `Summary.of` take neither the
provenance nor the hints. The provenance, the enclosing defs and the key-read hints are found by the
obligation's label. So two obligations with one label get one provenance, the enclosing def of the
last of them, and the hint of the last of them that has one.
-/

namespace StrataPython.Dyn.Verify

open Lean StrataDDM Strata.Dyn.Verify
open StrataPython (stmt expr)
open StrataPython.AstWalk (Node)
open StrataPython.Specs (SpecType Signature)

public section

@[expose] section

/-! ## Checks -/

/-- What a finding checks, as a report names it. -/
inductive Check where
  /-- Code that the lowering doesn't model. -/
  | gap
  /-- An exception that may escape from a call of an extern function. -/
  | callMayRaise
  /-- An exception that another operation may raise. -/
  | mayRaise
  /-- A key that a read of a mapping may not find. -/
  | keyRead
  | requires
  /-- A `requires` of a property whose clauses deny the operations that carry them. -/
  | write
  | ensures
  /-- One of PyHard's own checks. -/
  | fault
  deriving DecidableEq, Repr, Inhabited

/-- A check as a report names it. -/
def Check.text : Check → String
  | .gap => "gap"
  | .callMayRaise => "call-may-raise"
  | .mayRaise => "may-raise"
  | .keyRead => "key-read"
  | .requires => "requires"
  | .write => "write"
  | .ensures => "ensures"
  | .fault => "fault"

/-- The rank of a check in the order of a report's findings at one range. -/
def Check.rank : Check → Nat
  | .gap => 0
  | .callMayRaise => 1
  | .mayRaise => 2
  | .keyRead => 3
  | .requires => 4
  | .write => 5
  | .ensures => 6
  | .fault => 7

/-! ## Where an obligation comes from -/

/-- A function that a check names: its module and its name in the module. -/
structure Callee where
  module : String
  function : String
  deriving DecidableEq, Hashable, Repr, Inhabited

/-- A clause that an obligation checks: its position among its function's clauses, and its range
in its module's source, when the lowering gives one. -/
structure ClauseRef where
  position : Nat
  site : Option Site := none
  deriving DecidableEq, Repr, Inhabited

/-- What the lowering says that an obligation checks. -/
inductive Provenance where
  /-- An escape goal at a raising exit of a call of an extern function. -/
  | callRaise (callee : Callee)
  /-- An escape goal at another operation. -/
  | raise
  /-- The check that a read of a mapping finds its key. -/
  | keyRead (key : String)
  /-- A `requires` of the callee, at a call. -/
  | requires (callee : Callee) (clause : ClauseRef)
  /-- A checked `ensures` of a function. -/
  | ensures (function : Callee) (clause : ClauseRef)
  | fault
  | gap
  deriving DecidableEq, Repr, Inhabited

/-- The kind of the obligations that a provenance describes. -/
def Provenance.kind : Provenance → Kind
  | .callRaise _ | .raise | .keyRead _ => .escape
  | .requires .. => .precondition
  | .ensures .. => .postcondition
  | .fault => .fault
  | .gap => .gap

/-- The provenance of each obligation, by its verifier's label. -/
abbrev Provenances := Std.HashMap String Provenance

/-- The provenance of `o` in `ps`, when it describes an obligation of `o`'s kind. -/
def provenanceOf (ps : Provenances) (o : Obligation) : Option Provenance :=
  (ps[o.id]?).filter (·.kind == o.kind)

/-- Whether the property with tag `t` of `p` has the shape `deny` with the check name "write". -/
def writeCheck (p : Profile) (t : Option String) : Bool :=
  match t.bind p.property? with
  | some { shape := .deny _ (some "write"), .. } => true
  | _ => false

/-- The check of obligation `o` under profile `p`, with its provenance `prov`: the obligation's
kind, refined by the provenance for an escape goal. -/
def checkOf (p : Profile) (o : Obligation) (prov : Option Provenance) : Check :=
  match o.kind, prov with
  | .gap, _ => .gap
  | .fault, _ => .fault
  | .escape, some (.callRaise _) => .callMayRaise
  | .escape, some (.keyRead _) => .keyRead
  | .escape, _ => .mayRaise
  | .precondition, _ => if writeCheck p o.property then .write else .requires
  | .postcondition, _ => .ensures

/-! ## Describing a finding -/

/-- What describing the findings of a run reads besides the run. None of it reaches the
decision. Only `Inputs.make` builds one, with the facts that the script's tree gives. -/
structure Inputs where
  private mk ::
  profile : Profile
  /-- The report entries of the generated module. -/
  entries : Entries
  provenance : Provenances
  /-- The script's bytes. -/
  script : ByteArray
  /-- The source bytes of each model module, by its name. -/
  models : Std.HashMap String ByteArray
  /-- The display name of each function of the profile's model modules. -/
  names : Std.HashMap Callee String
  /-- The report entry of each function of the generated module, by its name. -/
  operations : Std.HashMap String OperationEntry
  /-- The innermost def of the script that holds each finding's range, by the obligation's label;
  a finding without one is in the module's body. -/
  functions : Std.HashMap String String
  /-- The hint of each key read, by the obligation's label. -/
  keyHints : Std.HashMap String Json

/-- The name that a report gives the enclosing function of a finding in the module's body. -/
def moduleFunction : String := "<module>"

/-- The source text of site `s`: of the script, or of the model module that it names. -/
def Inputs.textAt (i : Inputs) (s : Site) : Option String :=
  let bytes := if s.module == scriptModule then some i.script else i.models[s.module]?
  bytes.bind fun b => if s.start ≤ s.stop && s.stop ≤ b.size then String.fromUTF8? (b.extract s.start s.stop) else none

/-- The function that provenance `p` names: the callee of a call, or the function of an
`ensures`. -/
def Provenance.callee? : Provenance → Option Callee
  | .callRaise c | .requires c _ | .ensures c _ => some c
  | _ => none

/-- The clause that provenance `p` names. -/
def Provenance.clause? : Provenance → Option ClauseRef
  | .requires _ c | .ensures _ c => some c
  | _ => none

/-- Whether the property with tag `t` of `p` has the shape `requires`. -/
def requiresShape (p : Profile) (t : Option String) : Bool :=
  match t.bind p.property? with
  | some { shape := .requires .., .. } => true
  | _ => false

/-- The hint that the report entry of a callee whose display name is `d` gives a check `c` of
it: "may-raise" at a call of an operation that may raise, and "one-page" at a `requires` of a read
function whose property has the shape `requires` (`listing`), not at its other clauses, e.g. the
schema of its parameter. -/
def entryHint (c : Check) (d : String) (listing : Bool) : OperationEntry → Option Json
  | .write _ _ r | .denied _ r | .readOnly r =>
    if c == .callMayRaise then some (Json.mkObj [("fact", "may-raise"), ("operation", d), ("raises", r)])
    else none
  | .onePage t k m =>
    if c == .requires && listing then
      some (Json.mkObj [("fact", "one-page"), ("outputToken", t), ("limitKey", k), ("limitMax", toJson m)])
    else none

/-- The access-level hint that a callee's report entry gives a "write" check of it: only an
operation with an action has one. -/
def accessHint : OperationEntry → Option Json
  | .write a l _ => some (Json.mkObj [("fact", "access-level"), ("action", a), ("level", l)])
  | _ => none

/-- The description of obligation `o`'s finding under `i`. -/
def Inputs.describe (i : Inputs) (o : Obligation) : FindingDesc :=
  let prov := provenanceOf i.provenance o
  let check := checkOf i.profile o prov
  let callee := prov.bind (·.callee?)
  let display := callee.map fun c => i.names[c]?.getD c.function
  let entry := callee.bind fun c => if c.module == i.entries.module then i.operations[c.function]? else none
  let text := (o.site.bind i.textAt).getD o.id
  let inScript := callee.any (·.module == scriptModule)
  let site := match check, display with
    | .requires, some d | .write, some d => if inScript then "requires" else d
    | .ensures, some d => if inScript then "ensures" else d
    | .callMayRaise, some d => if inScript then text else d
    | _, _ => text
  let head := (findingPropertyOf i.profile o).getD check.text
  let fn := i.functions[o.id]?.getD moduleFunction
  let target : List (String × Json) := match display, entry with
    | some d, some e => [(if e.kind == .call then "operation" else "function", .str d)]
    | some d, none => [("function", .str d)]
    | none, _ => []
  let key : List (String × Json) := match prov with
    | some (.keyRead k) => [("key", .str k)]
    | _ => []
  let clause : List (String × Json) :=
    if check == .requires || check == .ensures then
      match (prov.bind (·.clause?)).bind (·.site) |>.bind i.textAt with
      | some t => [("clause", .str t)]
      | none => []
    else []
  let hint := match check, entry with
    | .keyRead, _ => i.keyHints[o.id]?
    | .write, some e => accessHint e
    | c, some e => entryHint c (display.getD "") (requiresShape i.profile o.property) e
    | _, none => none
  { rank := check.rank, clausePos := ((prov.bind (·.clause?)).map (·.position)).getD 0,
    idPrefix := s!"{head}/{fn}/{site}",
    fields := [("check", .str check.text)] ++ target ++ key ++ clause ++
      (hint.map fun h => [("hint", h)]).getD [] }

namespace Findings

/-! ## Innermost intervals -/

/-- The number of leading entries of `ends`, which never increase, that are at least `b`, by
binary search between `lo` and `hi`: every entry before `lo` is at least `b`, and none from `hi`
on is. -/
def countAtLeast (ends : Array Nat) (b lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if ends[mid]! ≥ b then countAtLeast ends b (mid + 1) hi else countAtLeast ends b lo mid
  else lo
termination_by hi - lo

/-- For each range `(a, b)` of `qs`, the value of the innermost interval `(s, e, v)` of `ivs` that
holds it (`s ≤ a` and `b ≤ e`), if one does. Any two intervals of `ivs` must nest or not
overlap. One sweep over both, sorted by start, keeps a stack of the open intervals, each of which
holds the next, so that their ends never increase; the innermost one that holds a range is found
by binary search on the ends. Time O((n + k) log (n + k)) for n intervals and k ranges. -/
def innermostOf {β : Type} (ivs : Array (Nat × Nat × β)) (qs : Array (Nat × Nat)) :
    Array (Option β) := Id.run do
  let ivs := (ivs.toList.mergeSort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.1 ≥ y.2.1)).toArray
  let order := (List.range qs.size).mergeSort fun i j => qs[i]!.1 ≤ qs[j]!.1
  let mut out : Array (Option β) := Array.replicate qs.size none
  let mut ends : Array Nat := #[]
  let mut vals : Array β := #[]
  let mut next := 0
  for qi in order do
    let a := qs[qi]!.1
    let b := qs[qi]!.2
    -- Open each interval that starts at or before `a`, after closing those that end at or before
    -- its start, which hold none of the ranges after it.
    for _ in [next:ivs.size] do
      let some (s, e, v) := ivs[next]? | break
      if s > a then break
      for _ in [0:ends.size] do
        if ends.back?.any (· ≤ s) then
          ends := ends.pop
          vals := vals.pop
        else break
      ends := ends.push e
      vals := vals.push v
      next := next + 1
    let k := countAtLeast ends b 0 ends.size
    if k > 0 then out := out.set! qi vals[k - 1]?
  return out

/-! ## The enclosing functions -/

/-- The bytes of range `r`. -/
def bytesOf (r : SourceRange) : Nat × Nat := (r.start.byteIdx, r.stop.byteIdx)

/-- Each def of the tree `nodes`, with its range and its name. -/
def defsOf (nodes : Array (Node SourceRange)) : Array (Nat × Nat × String) :=
  nodes.filterMap fun
    | .stmt (.FunctionDef r n ..) | .stmt (.AsyncFunctionDef r n ..) =>
      some (r.start.byteIdx, r.stop.byteIdx, n.val)
    | _ => none

/-- The name of the innermost def of `defs` that holds each range of `qs`, or `<module>`. -/
def enclosingFunctions (defs : Array (Nat × Nat × String)) (qs : Array (Nat × Nat)) : Array String :=
  (innermostOf defs qs).map (·.getD moduleFunction)

/-! ## Shapes: what a name holds, by the models -/

/-- A step from a value to a value inside it. -/
inductive Seg where
  | member (key : String)
  | element
  deriving DecidableEq, Repr, Inhabited

/-- The member path that `p`, last step first, names: "Regions[].RegionName". -/
def pathText (p : List Seg) : String :=
  p.reverse.foldl (fun out s => match s with
    | .member k => if out.isEmpty then k else out ++ "." ++ k
    | .element => out ++ "[]") ""

/-- What a value is, by the models: a part of an operation's answer, its member path from the
answer (last step first), and its type. -/
structure Shape where
  operation : String
  path : List Seg
  type : SpecType

/-- What the models of the generated module give the resolution: its name, its type definitions
and the return type of each function. -/
structure Models where
  module : String
  typeDefs : Std.HashMap String SpecType
  returns : Std.HashMap String SpecType
  /-- The key that each read function reads from an answer. -/
  readKeys : Std.HashMap String String

/-- The models of the generated module `module`, from its PySpec signatures `sigs`, with the read
functions `reads`. -/
def Models.of (module : String) (sigs : Array Signature) (reads : List ReadFunction) : Models :=
  let (typeDefs, returns) := sigs.foldl (fun (ts, rs) s => match s with
    | .typeDef d => (ts.insert d.name d.definition, rs)
    | .functionDecl d => (ts, rs.insert d.name d.returnType)
    | _ => (ts, rs)) (({} : Std.HashMap String SpecType), ({} : Std.HashMap String SpecType))
  { module, typeDefs, returns, readKeys := Std.HashMap.ofList (reads.map fun r => (r.function, r.key)) }

/-- `t`, with each name of a type definition of the module replaced by its definition, at most
as many times as the module has definitions. -/
def Models.deref (m : Models) (t : SpecType) : SpecType := Id.run do
  let mut t := t
  for _ in [0:m.typeDefs.size] do
    if t.idents.size == 1 && t.typedDicts.isEmpty && t.intLits.isEmpty && t.stringLits.isEmpty then
      let some i := t.idents[0]? | break
      if !i.args.isEmpty || toString i.name.pythonModule != m.module then break
      let some d := m.typeDefs[i.name.name]? | break
      t := d
    else break
  return t

/-- The member `k` of a value of shape `sh`, when its type is a TypedDict that declares `k`. -/
def Models.member (m : Models) (sh : Shape) (k : String) : Option Shape := do
  let fs ← (m.deref sh.type).asTypedDict
  let f ← fs.find? (·.name == k)
  pure { sh with path := .member k :: sh.path, type := f.type }

/-- An element of a value of shape `sh`, when its type is a list or a sequence. -/
def Models.element (m : Models) (sh : Shape) : Option Shape := do
  let t ← (m.deref sh.type).extractElementType
  pure { sh with path := .element :: sh.path, type := t }

/-- The shape of what the call that record `r` names gives: the operation's answer, or a read's
member of it. -/
def Models.ofRecord (m : Models) (r : CallRecord) : Option Shape := do
  let t ← m.returns[r.function]?
  let path := match r.kind with
    | .read => (m.readKeys[r.function]?).toList.map Seg.member
    | .call => []
  pure { operation := r.operation, path, type := t }

/-- The hint of a read of key `k` from a value of shape `sh`: "optional" when its TypedDict
declares `k` as not required, "not-declared" with the declared keys in the model's order when it
doesn't declare `k`; none when the type isn't a TypedDict or `k` is required. -/
def Models.keyHint (m : Models) (sh : Shape) (k : String) : Option Json := do
  let fs ← (m.deref sh.type).asTypedDict
  match fs.find? (·.name == k) with
  | some f =>
    if f.required then none
    else some (Json.mkObj [("fact", "optional"), ("operation", sh.operation),
      ("member", pathText (.member k :: sh.path))])
  | none =>
    some (Json.mkObj [("fact", "not-declared"), ("operation", sh.operation),
      ("declared", Json.arr (fs.map (.str ·.name)))])

/-! ## Scopes and bindings -/

/-- The kind of a scope. -/
inductive ScopeKind where
  | module
  /-- A def or a lambda. -/
  | function
  | classBody
  | comprehension
  deriving DecidableEq, Repr, Inhabited

/-- A node that opens a scope: its kind, its range, the ranges inside it that the enclosing scope
evaluates (decorators, defaults, annotations, bases, a comprehension's first iterable), and the
names of its parameters. -/
structure ScopeNode where
  kind : ScopeKind
  start : Nat
  stop : Nat
  holes : Array (Nat × Nat)
  params : Array String

/-- The ranges of the expressions of `es`. -/
def rangesOf (es : Array (expr SourceRange)) : Array (Nat × Nat) := es.map (bytesOf ·.ann)

/-- The ranges that the scope enclosing a def or a lambda with parameters `args` evaluates: the
defaults and the annotations. -/
def argumentHoles (args : StrataPython.arguments SourceRange) : Array (Nat × Nat) :=
  match args with
  | .mk_arguments _ posonly plain vararg kwonly kwDefaults kwarg defaults =>
    let ann : StrataPython.arg SourceRange → Array (Nat × Nat)
      | .mk_arg _ _ a _ => (a.val.map (bytesOf ·.ann)).toArray
    rangesOf defaults.val ++
      kwDefaults.val.filterMap (fun | .some_expr _ e => some (bytesOf e.ann) | .missing_expr _ => none) ++
      (posonly.val ++ plain.val ++ vararg.val.toArray ++ kwonly.val ++ kwarg.val.toArray).flatMap ann

/-- The scope that node `n` opens, if it opens one. -/
def scopeNode? : Node SourceRange → Option ScopeNode
  | .stmt (.FunctionDef r _ args _ decos ret ..) | .stmt (.AsyncFunctionDef r _ args _ decos ret ..) =>
    some { kind := .function, start := r.start.byteIdx, stop := r.stop.byteIdx,
           holes := rangesOf decos.val ++ argumentHoles args ++ rangesOf ret.val.toArray,
           params := (AstWalk.argumentsIdentifiers args).map (·.1) }
  | .expr (.Lambda r args _) =>
    some { kind := .function, start := r.start.byteIdx, stop := r.stop.byteIdx,
           holes := argumentHoles args, params := (AstWalk.argumentsIdentifiers args).map (·.1) }
  | .stmt (.ClassDef r _ bases kws _ decos _) =>
    some { kind := .classBody, start := r.start.byteIdx, stop := r.stop.byteIdx,
           holes := rangesOf decos.val ++ rangesOf bases.val ++
             kws.val.map (fun | .mk_keyword _ _ v => bytesOf v.ann), params := #[] }
  | .expr (.ListComp r _ gens) | .expr (.SetComp r _ gens) | .expr (.GeneratorExp r _ gens)
  | .expr (.DictComp r _ _ gens) =>
    some { kind := .comprehension, start := r.start.byteIdx, stop := r.stop.byteIdx,
           holes := (gens.val[0]?.map fun | .mk_comprehension _ _ it _ _ => bytesOf it.ann).toArray,
           params := #[] }
  | _ => none

/-- The pieces of the scope `n`: its range after its first byte (where its keyword or bracket is,
so that the node itself lies in the enclosing scope), without its holes. -/
def ScopeNode.pieces (n : ScopeNode) : Array (Nat × Nat) := Id.run do
  let lo := n.start + 1
  let holes := (n.holes.toList.mergeSort fun x y => x.1 ≤ y.1).toArray
  let mut cur := lo
  let mut out : Array (Nat × Nat) := #[]
  for (hs, he) in holes do
    let hs := max hs lo
    let he := min he n.stop
    if hs < he then
      if cur < hs then out := out.push (cur, hs)
      cur := max cur he
  if cur < n.stop then out := out.push (cur, n.stop)
  return out

/-- The expression that a binding gives its name, and whether the name holds its elements (a
`for` target) rather than its value. -/
structure BindingSource where
  value : expr SourceRange
  iterates : Bool

/-- What starts a spine: a call that a record names, a name (with the range of its use), or
an expression that doesn't resolve. -/
inductive Root where
  | record (r : CallRecord)
  | name (x : String) (use : Nat × Nat)
  | unresolved
  deriving Inhabited

/-- The spine of an expression: its root, and the keys read from it, first key first. -/
structure Spine where
  root : Root
  keys : List String
  deriving Inhabited

/-- The text of a str constant. -/
def strConst? : expr SourceRange → Option String
  | .Constant _ (.ConString _ s) _ => some s.val
  | _ => none

/-- Whether `e` is an empty list, dict or tuple display: a default of `get` that gives no element
and no member of its own. -/
def emptyDisplay : expr SourceRange → Bool
  | .List _ es _ | .Tuple _ es _ => es.val.isEmpty
  | .Dict _ ks vs => ks.val.isEmpty && vs.val.isEmpty
  | _ => false

/-- The spine of `e`, with the records `records` by range: from `y["K"]`, `y.get("K")` and
`y.get("K", D)` with `D` an empty display, no keyword, down to `y`, until a call that a record
names or a name; at most `bound` steps. Any other default may give the script's own value, which
isn't a member of an answer, so the spine stops there, unresolved. -/
def spineOf (records : Std.HashMap (Nat × Nat) CallRecord) (bound : Nat) (e : expr SourceRange) :
    Spine := Id.run do
  let mut cur := e
  let mut keys : List String := []
  for _ in [0:bound] do
    match cur with
    | .Name r x _ => return { root := .name x.val (bytesOf r), keys }
    | .Subscript _ y k _ =>
      let some key := strConst? k | return { root := .unresolved, keys }
      keys := key :: keys
      cur := y
    | .Call r f args kws =>
      if let some rec := records[bytesOf r]? then return { root := .record rec, keys }
      match f, args.val[0]? with
      | .Attribute _ y m _, some a =>
        let some key := strConst? a | return { root := .unresolved, keys }
        if m.val != "get" || !kws.val.isEmpty || args.val.size > 2 then return { root := .unresolved, keys }
        if let some d := args.val[1]? then
          unless emptyDisplay d do return { root := .unresolved, keys }
        keys := key :: keys
        cur := y
      | _, _ => return { root := .unresolved, keys }
    | _ => return { root := .unresolved, keys }
  return { root := .unresolved, keys }

/-- What the resolution of the script's names reads besides the tree. -/
structure TreeInputs where
  /-- The verified tree. -/
  tree : Array (stmt SourceRange)
  /-- The records of the runtime's command. -/
  records : Array CallRecord
  models : Models

/-- What the tree gives the findings: the enclosing function and the key-read hint of each
finding that has one, by the obligation's label, and how many bindings the resolution resolved. -/
structure TreeFacts where
  functions : Std.HashMap String String := {}
  keyHints : Std.HashMap String Json := {}
  resolutions : Nat := 0

/-- The facts of tree `t` for the findings at the script's ranges `sites` (label, start, stop),
and the key reads `keyReads` (label, start, stop, key), each the range of a subscript.

1. One walk lists the nodes (`AstWalk.nodes`): the scopes, the names, the subscripts, the defs,
   and the bindings of one name by `x = E` and `for x in E`.
2. One sweep (`innermostOf`) gives each name, scope and binding statement the scope whose pieces
   hold it, and each finding its innermost def.
3. Each scope's bindings are counted by name: names (stored or deleted), the names of defs and
   classes (in the enclosing scope), parameters, imports, `except ... as` and match captures. A
   walrus in a comprehension binds in the scope that encloses the comprehensions. A name that any
   scope declares `global` or `nonlocal` never resolves, by one set of these names over the tree.
4. One walk over the scopes, with the innermost binding scope of each name in a table that each
   scope extends and restores, gives the use of each spine's root name its binding scope; a class
   body's bindings are seen only in the class body itself.
5. Each binding that its scope makes alone is resolved once, along the chain of the bindings that
   it reads, by a work list, and each key read's subject is resolved through them. -/
def treeFacts (t : TreeInputs) (sites : Array (String × Nat × Nat))
    (keyReads : Array (String × Nat × Nat × String)) : TreeFacts := Id.run do
  let nodes := AstWalk.nodes t.tree
  let bound := nodes.size + 1
  let records : Std.HashMap (Nat × Nat) CallRecord :=
    t.records.foldl (fun m r => m.insert (r.start, r.stop) r) {}
  -- 1. The walk.
  let mut scopes : Array ScopeNode := #[]
  let mut names : Array (Nat × Nat × String × Bool) := #[]
  let mut walrus : Std.HashSet (Nat × Nat) := {}
  let mut subscripts : Std.HashMap (Nat × Nat) (expr SourceRange) := {}
  let mut sources : Std.HashMap (Nat × Nat) BindingSource := {}
  -- Statements that bind names: their range and the names.
  let mut stmtBinds : Array (Nat × Nat × Array String) := #[]
  -- The names that a `global` or `nonlocal` statement declares.
  let mut declared : Std.HashSet String := {}
  let mut limit := 1
  for n in nodes do
    if let some s := scopeNode? n then scopes := scopes.push s
    match n with
    | .expr e => limit := max limit (e.ann.stop.byteIdx + 1)
    | .stmt s => limit := max limit (s.ann.stop.byteIdx + 1)
    match n with
    | .expr (.Name r x ctx) =>
      names := names.push (r.start.byteIdx, r.stop.byteIdx, x.val, match ctx with | .Load _ => false | _ => true)
    | .expr (.NamedExpr _ tgt _) => walrus := walrus.insert (bytesOf tgt.ann)
    | .expr (.Subscript r y _ _) => subscripts := subscripts.insert (bytesOf r) y
    | .stmt (.Assign _ ts v _) =>
      if let #[.Name r _ _] := ts.val then sources := sources.insert (bytesOf r) { value := v, iterates := false }
    | .stmt (.For _ (.Name r _ _) it ..) | .stmt (.AsyncFor _ (.Name r _ _) it ..) =>
      sources := sources.insert (bytesOf r) { value := it, iterates := true }
    | .stmt (.FunctionDef r x ..) | .stmt (.AsyncFunctionDef r x ..) | .stmt (.ClassDef r x ..) =>
      stmtBinds := stmtBinds.push (r.start.byteIdx, r.stop.byteIdx, #[x.val])
    | .stmt (.Import r as) | .stmt (.ImportFrom r _ as _) =>
      stmtBinds := stmtBinds.push (r.start.byteIdx, r.stop.byteIdx, as.val.map (fun
        | .mk_alias _ m a => (a.val.map (·.val)).getD ((m.val.splitOn ".").headD m.val)))
    | .stmt (.Global _ xs) | .stmt (.Nonlocal _ xs) =>
      declared := xs.val.foldl (fun d x => d.insert x.val) declared
    | .stmt (.Try r _ hs _ _) | .stmt (.TryStar r _ hs _ _) =>
      stmtBinds := stmtBinds.push (r.start.byteIdx, r.stop.byteIdx,
        hs.val.filterMap (fun | .ExceptHandler _ _ x _ => x.val.map (·.val)))
    | .stmt (.Match r _ cases) =>
      stmtBinds := stmtBinds.push (r.start.byteIdx, r.stop.byteIdx,
        cases.val.flatMap (fun | .mk_match_case _ p _ _ => (AstWalk.patternCaptures p).map (·.1)))
    | _ => pure ()
    match n with
    | .expr (.ListComp _ _ gens) | .expr (.SetComp _ _ gens) | .expr (.GeneratorExp _ _ gens)
    | .expr (.DictComp _ _ _ gens) =>
      for g in gens.val do
        if let .mk_comprehension _ (.Name r _ _) it _ _ := g then
          sources := sources.insert (bytesOf r) { value := it, iterates := true }
    | _ => pure ()
  -- 2. The sweep. Scope 0 is the module, and scope `j + 1` is `scopes[j]`.
  let mut pieces : Array (Nat × Nat × Nat) := #[(0, limit, 0)]
  for h : j in [0:scopes.size] do
    for (a, b) in scopes[j].pieces do pieces := pieces.push (a, b, j + 1)
  let scopeQs := scopes.map fun s => (s.start, s.stop)
  let nameQs := names.map fun (a, b, _, _) => (a, b)
  let stmtQs := stmtBinds.map fun (a, b, _) => (a, b)
  let found := innermostOf pieces (scopeQs ++ nameQs ++ stmtQs)
  let scopeOf (i : Nat) : Nat := (found[i]?.bind id).getD 0
  let parents : Array Nat := #[0] ++ (Array.range scopes.size).map scopeOf
  let kinds : Array ScopeKind := #[.module] ++ scopes.map (·.kind)
  -- The scope that encloses each scope's comprehensions: a scope's parent comes before it.
  let mut outer : Array Nat := #[0]
  for h : j in [0:scopes.size] do
    let p := parents[j + 1]!
    outer := outer.push (if scopes[j].kind == .comprehension then outer[p]! else j + 1)
  -- 3. The bindings, counted by scope and name, with the source of a binding by `x = E` or
  -- `for x in E`.
  let mut counts : Std.HashMap (Nat × String) Nat := {}
  let mut sole : Std.HashMap (Nat × String) BindingSource := {}
  let mut useScope : Std.HashMap (Nat × Nat) Nat := {}
  for h : i in [0:names.size] do
    let (a, b, x, store) := names[i]
    let s := scopeOf (scopes.size + i)
    if store then
      let s := if walrus.contains (a, b) then outer[s]! else s
      counts := counts.insert (s, x) (counts.getD (s, x) 0 + 1)
      if let some src := sources[(a, b)]? then sole := sole.insert (s, x) src
    else useScope := useScope.insert (a, b) s
  for h : j in [0:scopes.size] do
    for x in scopes[j].params do counts := counts.insert (j + 1, x) (counts.getD (j + 1, x) 0 + 1)
  for h : i in [0:stmtBinds.size] do
    let (_, _, xs) := stmtBinds[i]
    let s := scopeOf (scopes.size + names.size + i)
    for x in xs do counts := counts.insert (s, x) (counts.getD (s, x) 0 + 1)
  -- The names that each scope binds.
  let mut bindsIn : Array (Array String) := Array.replicate (scopes.size + 1) #[]
  for ((s, x), _) in counts.toList do bindsIn := bindsIn.modify s (·.push x)
  -- The spines: of each binding source, and of each key read's subject.
  let soleList := sole.toList
  let bindingIds : Std.HashMap (Nat × String) Nat :=
    soleList.zipIdx.foldl (fun m ((k, _), i) => if counts.getD k 0 == 1 then m.insert k i else m) {}
  let bindingSpines : Array (Spine × Bool) :=
    soleList.toArray.map fun (_, src) => (spineOf records bound src.value, src.iterates)
  let readSpines : Array (Option Spine) := keyReads.map fun (_, a, b, _) =>
    (subscripts[(a, b)]?).map (spineOf records bound)
  -- 4. The binding scope of each root's name, by one walk over the scopes.
  let rootUses : Array (Nat × Nat × String) :=
    (bindingSpines.map (·.1) ++ readSpines.filterMap id).filterMap fun sp => match sp.root with
      | .name x u => some (u.1, u.2, x)
      | _ => none
  let mut children : Array (Array Nat) := Array.replicate (scopes.size + 1) #[]
  for j in [1:scopes.size + 1] do children := children.modify parents[j]! (·.push j)
  let mut usesIn : Array (Array (Nat × Nat × String)) := Array.replicate (scopes.size + 1) #[]
  for (a, b, x) in rootUses do
    usesIn := usesIn.modify (useScope.getD (a, b) 0) (·.push (a, b, x))
  let mut bindingScope : Std.HashMap (Nat × Nat) Nat := {}
  let mut env : Std.HashMap String Nat := {}
  let mut undo : Array (String × Option Nat) := #[]
  -- Each entry is a scope to enter, or the size of the undo log to restore on leaving one.
  let mut work : Array (Sum Nat Nat) := #[.inl 0]
  for _ in [0:2 * (scopes.size + 1) + 1] do
    let some w := work.back? | break
    work := work.pop
    match w with
    | .inr mark =>
      for _ in [0:undo.size] do
        if undo.size ≤ mark then break
        let some (x, old) := undo.back? | break
        undo := undo.pop
        env := match old with | some s => env.insert x s | none => env.erase x
    | .inl s =>
      let mark := undo.size
      let cls := kinds[s]! == .classBody
      unless cls do
        for x in bindsIn[s]! do
          undo := undo.push (x, env[x]?)
          env := env.insert x s
      for (a, b, x) in usesIn[s]! do
        let found := if cls && counts.contains (s, x) then some s else env[x]?
        if let some bs := found then bindingScope := bindingScope.insert (a, b) bs
      work := work.push (.inr mark)
      for c in children[s]!.reverse do work := work.push (.inl c)
  -- 5. The resolution. `memo[i]` is the shape of binding `i`, once it is resolved.
  let m := t.models
  let rootDep (sp : Spine) : Option Nat := match sp.root with
    | .name x u => if declared.contains x then none else (bindingScope[u]?).bind fun s => bindingIds[(s, x)]?
    | _ => none
  let follow (base : Option Shape) (sp : Spine) (iterates : Bool) : Option Shape :=
    let sh := sp.keys.foldl (fun sh k => sh.bind (m.member · k)) base
    if iterates then sh.bind m.element else sh
  let rootShape (sp : Spine) (memo : Array (Option (Option Shape))) : Option Shape :=
    match sp.root with
    | .record r => m.ofRecord r
    | .name .. => ((rootDep sp).bind fun d => memo[d]?.bind id).bind id
    | .unresolved => none
  let mut memo : Array (Option (Option Shape)) := Array.replicate bindingSpines.size none
  let mut visiting : Array Bool := Array.replicate bindingSpines.size false
  let mut resolutions := 0
  let mut keyHints : Std.HashMap String Json := {}
  for h : q in [0:keyReads.size] do
    let (label, _, _, key) := keyReads[q]
    let some sp := readSpines[q]! | continue
    -- The chain of the bindings that the subject reads and that aren't resolved yet, the
    -- subject's own first.
    let mut chain : Array Nat := #[]
    let mut cur := rootDep sp
    for _ in [0:bindingSpines.size + 1] do
      let some d := cur | break
      if memo[d]!.isSome || visiting[d]! then break
      visiting := visiting.set! d true
      chain := chain.push d
      cur := rootDep bindingSpines[d]!.1
    -- Resolve them from the last, which reads a resolved binding, a record, nothing or a binding
    -- of the chain itself (a cycle, which resolves to nothing).
    for d in chain.reverse do
      let (bsp, it) := bindingSpines[d]!
      memo := memo.set! d (some (follow (rootShape bsp memo) bsp it))
      resolutions := resolutions + 1
    if let some sh := follow (rootShape sp memo) sp false then
      if let some j := m.keyHint sh key then keyHints := keyHints.insert label j
  -- The enclosing functions.
  let defs := defsOf nodes
  let fns := enclosingFunctions defs (sites.map fun (_, a, b) => (a, b))
  let functions : Std.HashMap String String :=
    (sites.zip fns).foldl (fun f ((l, _, _), n) => f.insert l n) {}
  return { functions, keyHints, resolutions }

end Findings

end

/-- What describing the findings of the obligations `os` reads, under the profile `profile`, with
the report entries `entries`, the provenance `provenance`, the script's bytes `script` and the model
modules' bytes `models`: the display names and the report entries in tables, and what tree `t`
gives the obligations that weren't proved: the enclosing function of each one at a range of the
script, and the hint of each key read there. -/
def Inputs.make (profile : Profile) (entries : Entries) (provenance : Provenances) (script : ByteArray)
    (models : Std.HashMap String ByteArray) (t : Findings.TreeInputs) (os : Array Obligation) : Inputs :=
  let names : Std.HashMap Callee String := profile.modules.foldl (fun m e =>
    e.displayNames.foldl (fun m (f, d) => m.insert { module := e.module, function := f } d) m) {}
  let unproved := os.filter (·.verdict != .proved)
  let sites := unproved.filterMap fun o => o.site.bind fun s =>
    if s.module == scriptModule then some (o.id, s.start, s.stop) else none
  let keyReads := unproved.filterMap fun o => match provenanceOf provenance o, o.site with
    | some (.keyRead k), some s => if s.module == scriptModule then some (o.id, s.start, s.stop, k) else none
    | _, _ => none
  let f := Findings.treeFacts t sites keyReads
  { profile, entries, provenance, script, models, names, operations := Std.HashMap.ofList entries.operations,
    functions := f.functions, keyHints := f.keyHints }

end -- public section

end StrataPython.Dyn.Verify
