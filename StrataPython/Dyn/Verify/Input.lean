/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Request
public import StrataPython.ReadPython
public import Std.Data.HashSet

set_option autoImplicit false

/-!
# The verify command's syntax tree

The runtime's command writes the script's Python syntax tree in Ion, from the bytes that PyHard
gave it (`Source`, in `Request.lean`). The tree's ranges are byte offsets into those bytes.
`readTree` reads a tree, and `checkRanges` refuses a tree whose ranges can't fit the bytes:
- a range that ends past the bytes, ends before it starts, or cuts a character;
- two import aliases, or two nodes that open a scope (a function, a class, a lambda or a
  comprehension), with the same range, since the translator finds both kinds by their range alone;
- a zero-width range, as inserted nodes have, that another such range repeats, or that starts where
  a node with a non-empty range starts, since admission finds some nodes by their start alone.
Only the nodes that CPython gives a location are checked for the last two rules: the others (an
operator, a context, a comprehension clause, the arguments of a function) carry an empty range at 0.
Each reads one tree; a run calls them on each tree that it reads.
-/

namespace StrataPython.Dyn.Verify

open StrataDDM Strata.Dyn.Verify Strata.Dyn.Util

public section

@[expose] section

/-- A node of the tree, as its generic form gives it: its name, or none for a leaf, and its range. -/
abbrev Node := Option QualifiedIdent × SourceRange

-- Each function pushes onto `acc`, and a sequence's items are visited by a tail call, so that the
-- stack grows with the tree's depth only, not with the length of a sequence.
mutual
/-- `acc`, then the nodes of an operation and of everything under it. -/
def opNodes (acc : Array Node) : OperationF SourceRange → Array Node
  | ⟨ann, name, args⟩ => argsNodes (acc.push (some name, ann)) args.toList
/-- `acc`, then the nodes of arguments. -/
def argsNodes (acc : Array Node) : List (ArgF SourceRange) → Array Node
  | [] => acc
  | a :: as => argsNodes (argNodes acc a) as
/-- `acc`, then the nodes of an argument. -/
def argNodes (acc : Array Node) : ArgF SourceRange → Array Node
  | .op o => opNodes acc o
  | .cat c => acc.push (none, c.ann)
  | .expr e => acc.push (none, e.ann)
  | .type t => acc.push (none, t.ann)
  | .ident ann _ | .num ann _ | .decimal ann _ | .strlit ann _ | .ustrlit ann _ _ | .bytes ann _ =>
    acc.push (none, ann)
  | .option ann none => acc.push (none, ann)
  | .option ann (some a) => argNodes (acc.push (none, ann)) a
  | .seq ann _ l => argsNodes (acc.push (none, ann)) l.toList
end

/-- The nodes of the tree `stmts`, in order. -/
def treeNodes (stmts : Array (StrataPython.stmt SourceRange)) : Array Node :=
  stmts.foldl (fun acc st => opNodes acc st.toAst) #[]

/-- The categories of the Python nodes that CPython gives a location. -/
def locatedCategories : List String :=
  ["stmt", "expr", "excepthandler", "arg", "keyword", "alias", "pattern", "type_param"]

/-- The category of each Python node name, by the dialect's declarations, built once. -/
def categories : Std.HashMap String String :=
  StrataPython.Python.declarations.foldl (fun m d => match d with
    | .op o => m.insert o.name o.category.name
    | _ => m) {}

/-- The category of a node named `n`, if it is a Python node. -/
def categoryOf (n : QualifiedIdent) : Option String :=
  if n.dialect == "Python" then categories[n.name]? else none

/-- The names of the nodes that open a scope. -/
def scopeNodes : List String :=
  ["FunctionDef", "AsyncFunctionDef", "ClassDef", "Lambda", "ListComp", "SetComp", "DictComp", "GeneratorExp"]

/-- A range as its two byte offsets. -/
def offsets (r : SourceRange) : Nat × Nat := (r.start.byteIdx, r.stop.byteIdx)

/-- The node `n` in words. -/
def nodeText (n : Node) : String :=
  let (a, b) := offsets n.2
  match n.1 with
  | some q => s!"the node {q.name} at bytes {a} to {b}"
  | none => s!"a part of a node at bytes {a} to {b}"

/-- Why the range of node `n` doesn't fit the source `s`, if it doesn't. -/
def rangeProblem (s : Source) (n : Node) : Option String :=
  let (a, b) := offsets n.2
  let cuts (i : Nat) := i < s.bytes.size && LineTable.isContinuation s.bytes[i]!
  if b > s.bytes.size then some s!"{nodeText n} ends past the source"
  else if a > b then some s!"{nodeText n} ends before it starts"
  else if cuts a || cuts b then some s!"{nodeText n} cuts a character"
  else none

/-- The first node of `ns` whose range repeats the range of a node before it, or that `seen` holds. -/
def firstRepeatedRange (ns : List Node) (seen : Std.HashSet (Nat × Nat)) : Option Node :=
  match ns with
  | [] => none
  | n :: rest => if seen.contains (offsets n.2) then some n else firstRepeatedRange rest (seen.insert (offsets n.2))

/-- Why the ranges of the tree `stmts` don't fit the source `s`, if they don't. -/
def checkRanges (s : Source) (stmts : Array (StrataPython.stmt SourceRange)) : Option String :=
  let nodes := (treeNodes stmts).toList
  let fail (why : String) := some s!"the tree doesn't match the source: {why}"
  match nodes.findSome? (rangeProblem s) with
  | some why => fail why
  | none =>
  let located := nodes.filter fun n => match n.1 with
    | some q => match categoryOf q with
      | some c => locatedCategories.contains c
      | none => false
    | none => false
  let named (k : String) := located.filter fun n => (n.1.map (·.name == k)).getD false
  if let some n := firstRepeatedRange (named "mk_alias") {} then
    fail s!"two import aliases have the same range, bytes {(offsets n.2).1} to {(offsets n.2).2}"
  else if let some n := firstRepeatedRange (located.filter fun n => (n.1.map (scopeNodes.contains ·.name)).getD false) {} then
    fail s!"two nodes that open a scope have the same range, bytes {(offsets n.2).1} to {(offsets n.2).2}"
  else
    let zero := located.filter fun n => n.2.start == n.2.stop
    let starts : Std.HashSet Nat := Std.HashSet.ofList
      ((located.filter fun n => n.2.start != n.2.stop).map (·.2.start.byteIdx))
    if let some n := firstRepeatedRange zero {} then
      fail s!"two zero-width nodes are at byte {(offsets n.2).1}"
    else if let some n := zero.find? (starts.contains ·.2.start.byteIdx) then
      fail s!"{nodeText n} is zero-width and starts where a node with a non-empty range starts"
    else none

/-- The tree that the Ion bytes `bytes` of the file `path` hold, if they hold a Python module. -/
def readTree (path : String) (bytes : ByteArray) :
    Except String (Array (StrataPython.stmt SourceRange)) :=
  StrataPython.readPythonStrataBytes path bytes

end

end -- public section

end StrataPython.Dyn.Verify
