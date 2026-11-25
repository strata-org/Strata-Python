/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Runtime
public import StrataPython.Dyn.Verify.Input
public import StrataPython.AstWalk

set_option autoImplicit false

/-!
# The two trees of a verify run

The runtime's command writes two trees of the script: the admitted tree, on which admission runs,
and the verified tree, which PyHard translates and verifies. The verified tree is the admitted tree
with each read of an answer's member replaced by a call of the runtime's read function for it, e.g.
`page.get("TableNames", [])` by `_pyhard_read_dynamodb_ListTables_TableNames(page)`, with the read
functions added to the import of the generated module. Admission's verdict is about the admitted
tree, so `checkTwoTrees` checks that the verified tree differs from it by exactly these
replacements, at exactly the ranges of the read records of result.json:
- at the range of each read record, the admitted tree has a call `N.get(K, [])` of a name `N`, with
  the read function's key `K` (from the manifest) and an empty list, and no keyword; the verified
  tree has, at the same place and range, a call of a name that is the record's read function, at
  the range of that key's constant, with the one argument `N` (its identifier, its context and its
  range), and no keyword. A read call that is a whole expression statement has its statement's
  range; the check takes the call;
- the one import that differs is an import from the generated module that the command's report
  entries describe, which holds the read functions, at the same range: the verified tree's aliases
  are the admitted tree's, unchanged and in order, then each read function of the records, once
  each and with no `as`. With reads, the admitted tree has exactly one absolute import from that
  module, and it is a statement of the module body, so the read functions are names of the module:
  an import inside `main` that gained them would make each read raise `UnboundLocalError`, which
  the script may catch;
- no identifier of the admitted tree (`AstWalk.identifiers`, every field of the syntax tree that
  holds one) is a read function of the manifest, so no binding of the admitted tree can be the one
  that a replacement's call reads;
- every other node is the same, node for node, ranges included.
Any other difference, a read record without its replacement, or a replacement without its record,
is reported. The trees come from the runtime's command, so the run has no verdict, by reason
"internal".

Which list a read name holds, and so which reads the command must replace, stays the command's
(its use rules): a read that the command didn't replace, with no record, leaves the two trees equal
there, and the check accepts it.

The two trees are walked together once, with one hash map from ranges to the read records, and
the imports that the walk sets aside are checked with hash sets, so the check is linear in the
trees' size.
-/

namespace StrataPython.Dyn.Verify

open StrataDDM Strata.Dyn.Verify

public section

@[expose] section

/-- Whether `q` names the Python node `n`. -/
def isPyNode (q : QualifiedIdent) (n : String) : Bool := q.dialect == "Python" && q.name == n

/-- What the walk of the two trees sets aside: the pairs of nodes at the read records' ranges, and
the pairs of `from` imports, each with whether it is a statement of the module body; the admitted
node comes first in each pair. -/
structure TreePairs where
  reads : Array (Operation × Operation) := #[]
  imports : Array (Operation × Operation × Bool) := #[]
  deriving Inhabited

/-- Whether an import's level is 0: an absolute import. -/
def isAbsolute (level : Ann (Option (StrataPython.int SourceRange)) SourceRange) : Bool :=
  match level.val with
  | none | some (.IntPos _ ⟨_, 0⟩) => true
  | _ => false

/-- The first difference of two nodes, in words. -/
def nodeDiff (a : Operation) : String :=
  let (s, e) := offsets a.ann
  s!"the trees differ at the node {a.name.name} at bytes {s} to {e}"

mutual
/-- `acc`, with the pairs that the walk of the admitted node `a` and the verified node `v` sets
aside: a call at a read record's range (`reads`, the set of those ranges), or a `from` import at the
same range in both trees, with `top`, whether the nodes are statements of the module body; or the
first difference of the two nodes. -/
def opPairs (reads : Std.HashSet (Nat × Nat)) (top : Bool) (acc : TreePairs) (a v : Operation) :
    Except String TreePairs :=
  match a with
  | ⟨ann, name, args⟩ =>
    if isPyNode name "Call" && reads.contains (offsets ann) then
      .ok { acc with reads := acc.reads.push (⟨ann, name, args⟩, v) }
    else if name != v.name || ann != v.ann || args.size != v.args.size then .error (nodeDiff ⟨ann, name, args⟩)
    else if isPyNode name "ImportFrom" then
      .ok { acc with imports := acc.imports.push (⟨ann, name, args⟩, v, top) }
    else argsPairs reads acc args.toList v.args.toList
/-- `acc`, with the pairs that the walks of the arguments `as` and `vs` set aside. -/
def argsPairs (reads : Std.HashSet (Nat × Nat)) (acc : TreePairs) :
    List Arg → List Arg → Except String TreePairs
  | [], [] => .ok acc
  | a :: as, v :: vs => match argPairs reads acc a v with
    | .ok acc => argsPairs reads acc as vs
    | .error e => .error e
  | a :: _, [] => .error s!"the trees differ in the arguments of a node at bytes {(offsets a.ann).1}"
  | [], v :: _ => .error s!"the trees differ in the arguments of a node at bytes {(offsets v.ann).1}"
/-- `acc`, with the pairs that the walk of the argument `a` and `v` sets aside. -/
def argPairs (reads : Std.HashSet (Nat × Nat)) (acc : TreePairs) (a v : Arg) :
    Except String TreePairs :=
  let fail := Except.error s!"the trees differ at bytes {(offsets a.ann).1} to {(offsets a.ann).2}"
  match a, v with
  | .op o, .op w => opPairs reads false acc o w
  | .option an (some x), .option vn (some y) => if an == vn then argPairs reads acc x y else fail
  | .option an none, .option vn none => if an == vn then .ok acc else fail
  | .seq an sa la, .seq vn sv lv =>
    if an == vn && sa == sv then argsPairs reads acc la.toList lv.toList else fail
  | .op _, _ | .option .., _ | .seq .., _ => fail
  | a, v => if a == v then .ok acc else fail
end

/-- The read call of the admitted tree at a record's range: `N.get(K, [])` of a name `N` in a load,
with the key `key`, an empty list and no keyword; gives `N` and the key constant's range. -/
def admittedRead (key : String) (e : StrataPython.expr SourceRange) :
    Option (StrataPython.expr SourceRange × SourceRange) :=
  match e with
  | .Call _ (.Attribute _ n ⟨_, attr⟩ (.Load _)) ⟨_, args⟩ ⟨_, kws⟩ =>
    match n, args.toList, kws.toList with
    | .Name _ _ (.Load _), [.Constant kr (.ConString _ ⟨_, k⟩) _, .List _ ⟨_, elts⟩ (.Load _)], [] =>
      if attr == "get" && k == key && elts.isEmpty then some (n, kr) else none
    | _, _, _ => none
  | _ => none

/-- Whether `e` is the verified tree's read call for the record's function `function` at range `r`:
a call at `r` of a name that is `function`, in a load, at range `keyRange`, with the one argument
`n` and no keyword. -/
def verifiedRead (function : String) (r keyRange : SourceRange) (n : StrataPython.expr SourceRange)
    (e : StrataPython.expr SourceRange) : Bool :=
  match e with
  | .Call cr (.Name fr ⟨_, f⟩ (.Load _)) ⟨_, args⟩ ⟨_, kws⟩ =>
    match args.toList, kws.toList with
    | [arg], [] => cr == r && fr == keyRange && f == function && arg.toAst == n.toAst
    | _, _ => false
  | _ => false

/-- The difference of the read pair `(a, v)` of the two trees, if any, given the record at its
range and the record's key. -/
def readPairProblem (record : CallRecord) (key : String) (a v : Operation) : Option String :=
  let at_ := s!"the read of '{record.function}' at bytes {record.start} to {record.stop}"
  match StrataPython.expr.ofAst a, StrataPython.expr.ofAst v with
  | .ok ea, .ok ev =>
    match admittedRead key ea with
    | none => some s!"{at_} isn't a call of get with the key '{key}' and an empty list in the admitted tree"
    | some (n, keyRange) =>
      if verifiedRead record.function a.ann keyRange n ev then none
      else some s!"{at_} isn't the read function's call in the verified tree"
  | _, _ => some s!"{at_} can't be read as an expression"

/-- The difference of the `from` imports `(a, v)` of the two trees, if any, or the aliases that the
verified import adds, each with its `as`, the module that it imports from, and whether it is
absolute: the verified aliases are the admitted ones, the same nodes in the same order, then the
added ones; everything else of the two imports is the same. -/
def importPair (a v : Operation) :
    Except String (Array (String × Option String) × Option String × Bool) := do
  let mut extra : Array Arg := #[]
  for (x, y) in a.args.zip v.args do
    match x, y with
    | .seq an sa la, .seq vn sv lv =>
      unless an == vn && sa == sv && la.size ≤ lv.size do throw (nodeDiff a)
      for i in [0:la.size] do
        unless la[i]! == lv[i]! do throw (nodeDiff a)
      extra := lv.extract la.size lv.size
    | _, _ => unless x == y do throw (nodeDiff a)
  match StrataPython.stmt.ofAst v with
  | .ok (.ImportFrom _ m ⟨_, aliases⟩ level) =>
    let added := (aliases.extract (aliases.size - extra.size) aliases.size).map fun al => (al.name, al.asname)
    return (added, m.val.map (·.val), isAbsolute level)
  | _ => throw (nodeDiff a)

/-- The difference between the admitted tree `admitted` and the verified tree `verified`, if any:
anything but the replacements of the read records of `o`, whose keys the manifest's read functions
`reads` give, and the read functions added to the one import of the generated module, a statement of
the module body. -/
def checkTwoTrees (reads : List ReadFunction) (o : CommandOutput)
    (admitted verified : Array (StrataPython.stmt SourceRange)) : Option String := Id.run do
  let readNames : Std.HashSet String := Std.HashSet.ofList (reads.map (·.function))
  let keys : Std.HashMap String String := reads.foldl (fun m r => m.insert r.function r.key) {}
  -- No identifier of the admitted tree is a read function's name.
  if let some (x, r) := (AstWalk.identifiers admitted).find? (readNames.contains ·.1) then
    return some s!"the admitted tree names the read function '{x}', at bytes {(offsets r).1} to {(offsets r).2}"
  let records := o.records.filter (·.kind == .read)
  let byRange : Std.HashMap (Nat × Nat) CallRecord :=
    records.foldl (fun m r => m.insert (r.start, r.stop) r) {}
  let ranges : Std.HashSet (Nat × Nat) := byRange.fold (fun s k _ => s.insert k) {}
  if admitted.size != verified.size then return some "the trees have different numbers of statements"
  let mut pairs : TreePairs := {}
  for (a, v) in admitted.zip verified do
    match opPairs ranges true pairs a.toAst v.toAst with
    | .ok p => pairs := p
    | .error e => return some e
  -- Each read record has exactly one replacement, of its form.
  let mut done : Std.HashSet (Nat × Nat) := {}
  for (a, v) in pairs.reads do
    let r := offsets a.ann
    let some record := byRange[r]? | return some (nodeDiff a)
    if done.contains r then return some s!"two calls of the admitted tree have the range of the read at bytes {r.1} to {r.2}"
    done := done.insert r
    let some key := keys[record.function]?
      | return some s!"the read record of '{record.function}' names no read function of the manifest"
    if let some why := readPairProblem record key a v then return some why
  if let some r := records.find? (fun r => !done.contains (r.start, r.stop)) then
    return some s!"the read record of '{r.function}' at bytes {r.start} to {r.stop} has no replacement"
  -- With reads, the admitted tree has one absolute import from the generated module of the read
  -- functions, a statement of the module body, and only it adds aliases: exactly the records' read
  -- functions, once each, without `as`.
  let owner := o.entries.module
  let wanted : Std.HashSet String := records.foldl (fun s r => s.insert r.function) {}
  let mut ownerImports := 0
  let mut added := false
  for (a, v, top) in pairs.imports do
    match importPair a v with
    | .error e => return some e
    | .ok (extra, module, absolute) =>
      let ofOwner := absolute && module == some owner
      if ofOwner then ownerImports := ownerImports + 1
      if extra.isEmpty then continue
      if added then return some s!"two imports of the verified tree add aliases: the second {nodeDiff a}"
      added := true
      unless ofOwner && o.modules.any (·.1 == owner) do
        return some s!"the verified tree adds aliases to an import that isn't of the generated module of the read functions: {nodeDiff a}"
      unless top do
        return some s!"the verified tree adds aliases to an import from '{owner}' that isn't a statement of the module body: {nodeDiff a}"
      if extra.any (·.2.isSome) then return some "the verified tree imports a read function with 'as'"
      let names : Std.HashSet String := extra.foldl (fun s (n, _) => s.insert n) {}
      unless names.size == extra.size && extra.all (wanted.contains ·.1) && names.size == wanted.size do
        return some s!"the verified tree's import adds {extra.toList.map (·.1)}, not the read functions of the records"
  if !wanted.isEmpty then
    unless ownerImports == 1 do
      return some s!"the admitted tree has {ownerImports} imports from '{owner}', not one"
    unless added do return some "the verified tree's import doesn't add the read functions of the records"
  return none

/-- The difference between the records of `o`, of both kinds, and the calls of the generated
module's functions in the verified tree `verified`, if any. The generated module `o.entries.module`
may be named only as the module of an absolute `from` import, none of whose aliases is `*` or has
`as`: an `import` of it, a relative import of it, an import from a submodule of it and an attribute
read on it are refused, and so is any naming of another generated module of `o`, whose functions no
record may name. Its functions are then the names that these imports bind. Each record names
a call at its range, of the name of the record's function, which such an import binds; and each
identifier that is such a name is either an alias of such an import or the callee of a call that a
record of the name's function names, at the call's range. So the records and the calls of the
generated module's functions match in both directions, and the functions that the later stages take
from the records are exactly those that the script calls. Two walks of the tree and checks with hash
sets make the check linear in the tree's size. -/
def checkCallRecords (o : CommandOutput) (verified : Array (StrataPython.stmt SourceRange)) :
    Option String := Id.run do
  let owner := o.entries.module
  let nodes := AstWalk.nodes verified
  -- The names that the imports from the generated module bind, and the ranges of their aliases.
  let mut bound : Std.HashSet String := {}
  let mut aliasRanges : Std.HashSet (Nat × Nat) := {}
  let mut importRanges : Std.HashSet (Nat × Nat) := {}
  for n in nodes do
    if let .stmt (.ImportFrom r m aliases level) := n then
      if isAbsolute level && m.val.map (·.val) == some owner then
        importRanges := importRanges.insert (offsets r)
        for al in aliases.val do
          match al with
          | .mk_alias ar x asName =>
            if x.val == "*" then return some s!"the verified tree imports * from '{owner}'"
            if asName.val.isSome then
              return some s!"the verified tree imports '{x.val}' from '{owner}' with 'as'"
            bound := bound.insert x.val
            aliasRanges := aliasRanges.insert (offsets ar)
  let byRange : Std.HashMap (Nat × Nat) CallRecord :=
    o.records.foldl (fun m r => m.insert (r.start, r.stop) r) {}
  if byRange.size != o.records.size then return some "two records of the runtime's command have one range"
  -- Each call of a bound name has its record.
  let mut callees : Std.HashSet (Nat × Nat) := {}
  let mut matched : Std.HashSet (Nat × Nat) := {}
  for n in nodes do
    if let .expr (.Call r (.Name fr x _) _ _) := n then
      if bound.contains x.val then
        let (s, e) := offsets r
        let some rec := byRange[(s, e)]?
          | return some s!"the call of '{x.val}' at bytes {s} to {e} has no record"
        unless rec.function == x.val do
          return some s!"the {rec.kind.text} record at bytes {s} to {e} names '{rec.function}', but the call there is of '{x.val}'"
        matched := matched.insert (s, e)
        callees := callees.insert (offsets fr)
  -- No other use of a bound name, and the generated module named only by those imports.
  let idents := AstWalk.identifiers verified
  let others : Std.HashSet String := o.modules.foldl (fun s (n, _) => if n == owner then s else s.insert n) {}
  if let some (x, r) := idents.find? fun (x, _) => others.contains x then
    return some s!"the verified tree names the generated module '{x}' at bytes {(offsets r).1} to {(offsets r).2}, but the records describe only '{owner}'"
  if let some (_, r) := idents.find? fun (x, r) => x == owner && !importRanges.contains (offsets r) then
    return some s!"the verified tree names the generated module '{owner}' at bytes {(offsets r).1} to {(offsets r).2}, other than as the module of an absolute from import"
  if let some (x, r) := idents.find? fun (x, r) =>
      bound.contains x && !callees.contains (offsets r) && !aliasRanges.contains (offsets r) then
    return some s!"the verified tree names '{x}' at bytes {(offsets r).1} to {(offsets r).2}, but not as the callee of a call"
  -- Each record names such a call.
  if let some r := o.records.find? (fun r => !matched.contains (r.start, r.stop)) then
    return some s!"the {r.kind.text} record of '{r.function}' at bytes {r.start} to {r.stop} names no call of an imported function of '{owner}'"
  return none

end

end -- public section

end StrataPython.Dyn.Verify
