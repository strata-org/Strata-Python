/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython.Admission
meta import StrataPython.ReadPython
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # The nesting check on trees that a rewrite changed

Each test parses a small module with the AST exporter, changes the tree as a rewrite could, and
runs the pass on the changed tree with the module's text. The nesting check (`nestingProblem?`)
rejects a tree whose positions don't nest as the tree does:
- a `...` constant that lies, by its range, in an annotation but isn't in it, which the
  value-constant rule also rejects, since it finds the annotations' constants in their trees;
- statements, or `except` clauses, out of their order;
- a node with the range of the node around it, and two ranges that overlap;
- a zero-width `{}` display at a byte where another node starts, and one with entries;
- an alias of an ordinary import inside an earlier statement;
- a zero-width import, as the verify command's call rewrite adds, after a statement that reads its
  name, inside another statement, whose alias starts after a read of its name, or whose alias
  lies at the end byte of a function's body, also where the next statement starts; and a read of
  `p.q` that only a zero-width `from p import q` after it would load;
- a zero-width node other than those that the call rewrite adds, e.g. an assignment's target.
A zero-width `{}` display at a byte of its own and a zero-width import as the module's first
statement, as the call rewrite adds them, and a `...` where the replaced value was, pass the check.
-/

namespace StrataPython.AdmissionNestingTest

open StrataPython (withPython stmt expr)
open StrataPython.Dyn.TestUtil (compilePython)
open StrataDDM (SourceRange)

/-- The range from byte `a` to byte `b`. -/
private meta def sp (a b : Nat) : SourceRange := ⟨⟨a⟩, ⟨b⟩⟩

/-- A `...` constant at byte `a`. -/
private meta def ellipsis (a : Nat) : expr SourceRange :=
  .Constant (sp a (a + 1)) (.ConEllipsis (sp a (a + 1))) ⟨sp a (a + 1), none⟩

/-- A test: the module's text, the change to its tree, the rules that reject the changed tree, and
a part of a rejection's message, if any. -/
private structure Case where
  name : String
  source : String
  change : Array (stmt SourceRange) → Option (Array (stmt SourceRange))
  rules : List String
  nesting : Option String := none
  /-- Other modules of the program, each by its name and text, as the exporter parses them. -/
  others : List (String × String) := []
  /-- The modules among `others` that are packages. -/
  packages : List String := []

/-- `def f(a: int)` and `x = 1`; byte 10 is inside the annotation `int`. -/
private meta def annotated : String := "def f(a: int) -> None:\n    pass\n\n\nx = 1\nprint(x)\n"

/-- The tree of `annotated` with `x = ...`, the `...` at byte `pos`. -/
private meta def ellipsisAt (pos : Nat) (ss : Array (stmt SourceRange)) :
    Option (Array (stmt SourceRange)) :=
  match (ss[1]? : Option (stmt SourceRange)) with
  | some (.Assign ar ts _ tc) => some (ss.set! 1 (.Assign ar ts (ellipsis pos) tc))
  | _ => none

/-- A module whose `except` clause tests `E` before `from m import E` binds it, and the module `m`
that defines the class `E`. -/
private meta def lateImport : String :=
  "x = 1\ntry:\n    y = [0][x]\nexcept E:\n    y = 0\nfrom m import E\nprint(x, y)\n"

private meta def moduleM : List (String × String) := [("m", "class E(Exception):\n    pass\n")]

/-- The import statement `s` at `r`, if given, with its aliases at `a`; a zero-width `r` makes it
the call rewrite's form. -/
private meta def placeImport (r? : Option SourceRange) (a : SourceRange) :
    stmt SourceRange → stmt SourceRange
  | .ImportFrom r m as l =>
    let r := r?.getD r
    .ImportFrom r m ⟨r?.getD as.ann, as.val.map fun
      | .mk_alias _ n x => .mk_alias a ⟨a, n.val⟩ ⟨a, x.val⟩⟩ l
  | s => s

/-- The tree `ss` with its statement 2, an import, at zero width at byte 1 and its alias at
`alias`, first if `first`, in its own place otherwise. -/
private meta def zeroImport (alias : Nat) (first : Bool) (ss : Array (stmt SourceRange)) :
    Option (Array (stmt SourceRange)) :=
  (ss[2]? : Option (stmt SourceRange)).map fun imp =>
    let imp := placeImport (some (sp 1 1)) (sp alias alias) imp
    if first then #[imp] ++ ss.eraseIdx! 2 else ss.set! 2 imp

/-- The end byte of the body of the first `def` of `ss`. -/
private meta def firstBodyStop (ss : Array (stmt SourceRange)) : Option Nat :=
  ss.findSome? fun
    | .FunctionDef _ _ _ body .. => (StrataPython.Admission.blockRange? body.val).map (·.stop.byteIdx)
    | _ => none

/-- `from m import g as len`, then a `def` and a read of `len`, with `m` defining `g`. -/
private meta def bodyEndImport : String :=
  "from m import g as len\ndef f() -> int:\n    return 0\n\n\nprint(len([1, 2]))\n"

private meta def moduleG : List (String × String) :=
  [("m", "def g(x: object) -> str:\n    return \"s\"\n")]

/-- The tree of `bodyEndImport` with its import at zero width at byte 1 and its alias at zero width
at the end byte of `f`'s body. -/
private meta def aliasAtBodyEnd (ss : Array (stmt SourceRange)) : Option (Array (stmt SourceRange)) := do
  let imp ← (ss[0]? : Option (stmt SourceRange))
  let stop ← firstBodyStop ss
  some (ss.set! 0 (placeImport (some (sp 1 1)) (sp stop stop) imp))

/-- The tree of `bodyEndImport` with its `print` statement starting at the end byte of `f`'s body,
its import at zero width one byte later, and the import's alias at zero width at that end byte. -/
private meta def aliasAtNextStart (ss : Array (stmt SourceRange)) :
    Option (Array (stmt SourceRange)) := do
  let imp ← (ss[0]? : Option (stmt SourceRange))
  let stop ← firstBodyStop ss
  let next ← match (ss[2]? : Option (stmt SourceRange)) with
    | some (.Expr r e) => some (stmt.Expr ⟨⟨stop⟩, r.stop⟩ e)
    | _ => none
  some ((ss.set! 0 (placeImport (some (sp (stop + 1) (stop + 1))) (sp stop stop) imp)).set! 2 next)

/-- A `def`, then `len = str`, then a read of `len`. -/
private meta def bodyEndAssign : String :=
  "def f() -> int:\n    return 0\nlen = str\nprint(len([1, 2]))\n"

/-- The tree of `bodyEndAssign` with its assignment starting at the end byte of `f`'s body, and its
target at zero width there. -/
private meta def assignAtBodyEnd (ss : Array (stmt SourceRange)) : Option (Array (stmt SourceRange)) := do
  let stop ← firstBodyStop ss
  match (ss[1]? : Option (stmt SourceRange)) with
  | some (.Assign r ts v tc) => match (ts.val[0]? : Option (expr SourceRange)) with
    | some (.Name _ x ctx) =>
      some (ss.set! 1 (.Assign ⟨⟨stop⟩, r.stop⟩ ⟨ts.ann, #[.Name (sp stop stop) ⟨sp stop stop, x.val⟩ ctx]⟩ v tc))
    | _ => none
  | _ => none

/-- The statement `i` of `ss`. -/
private meta def nth (ss : Array (stmt SourceRange)) (i : Nat) : Option (stmt SourceRange) := ss[i]?

private meta def cases : List Case := [
  { name := "ellipsis_in_annotation", source := annotated, change := ellipsisAt 10,
    rules := ["unmodelled-syntax", "value-constant"],
    nesting := some
      "a constant lies, by its range, in the name int, but the tree puts it in an assignment" },
  { name := "ellipsis_in_place", source := annotated, change := ellipsisAt 38,
    rules := ["value-constant"] },
  { name := "statements_swapped", source := "x = 1\nprint(x)\n",
    change := fun ss => some ss.reverse,
    rules := ["unmodelled-syntax"],
    nesting := some "an assignment starts before the end of the part before it in the module" },
  { name := "handlers_swapped",
    source := "try:\n    pass\nexcept ValueError:\n    pass\nexcept TypeError:\n    pass\n",
    change := fun ss => match nth ss 0 with
      | some (.Try r body hs orelse final) =>
        some #[.Try r body ⟨hs.ann, hs.val.reverse⟩ orelse final]
      | _ => none,
    rules := ["unmodelled-syntax"],
    nesting := some
      "an except clause starts before the end of the part before it in a try statement" },
  { name := "same_range", source := "x = 1\nprint(x)\n",
    change := fun ss => match nth ss 1 with
      | some (.Expr r (.Call cr f args kws)) =>
        match (args.val[0]? : Option (expr SourceRange)) with
        | some n@(.Name nr _ ctx) =>
          some (ss.set! 1 (.Expr r (.Call cr f ⟨args.ann, #[.Tuple nr ⟨nr, #[n]⟩ ctx]⟩ kws)))
        | _ => none
      | _ => none,
    rules := ["unmodelled-syntax"],
    nesting := some "the name x has the same range as a tuple display around it" },
  { name := "overlap", source := "x = (1, 2)\n",
    change := fun ss => match nth ss 0 with
      | some (.Assign ar ts (.Tuple tr es ctx) tc) =>
        match (es.val[0]? : Option (expr SourceRange)) with
        | some (.Constant _ k kind) =>
          let es := ⟨es.ann, es.val.set! 0 (.Constant (sp 5 11) k kind)⟩
          some #[.Assign ar ts (.Tuple tr es ctx) tc]
        | _ => none
      | _ => none,
    rules := ["unmodelled-syntax"],
    nesting := some "a constant and a tuple display overlap, but neither holds the other" },
  { name := "zero_width_dict_shared", source := "d = {}\n",
    change := fun ss => match nth ss 0 with
      | some (.Assign ar ts (.Dict _ ks vs) tc) =>
        some #[.Assign ar ts (.Dict (sp 0 0) ks vs) tc]
      | _ => none,
    rules := ["unmodelled-syntax"],
    nesting := some
      "a zero-width import statement or dict display at byte 0 starts where another node starts" },
  { name := "alias_in_earlier_statement", source := lateImport, others := moduleM,
    change := fun ss => (ss[2]? : Option (stmt SourceRange)).map fun imp =>
      ss.set! 2 (placeImport none (sp 2 3) imp),
    rules := ["unmodelled-syntax"],
    nesting := some
      "the import alias E lies, by its range, in an assignment, but the tree puts it in an import statement" },
  { name := "zero_width_import_after_read", source := lateImport, others := moduleM,
    change := zeroImport 2 false,
    rules := ["unmodelled-syntax"],
    nesting := some "the name E is read by a statement before the zero-width import of it" },
  { name := "zero_width_import_first", source := lateImport, others := moduleM,
    change := zeroImport 2 true, rules := [] },
  { name := "zero_width_alias_after_read", source := lateImport, others := moduleM,
    change := zeroImport 64 true,
    rules := ["except-clause", "unmodelled-syntax"],
    nesting := some
      "the name E is read at or before the start of the zero-width import alias that binds it" },
  { name := "zero_width_import_nested", source := lateImport, others := moduleM,
    change := fun ss => match nth ss 1, (ss[2]? : Option (stmt SourceRange)) with
      | some (.Try r body hs orelse final), some imp =>
        let imp := placeImport (some (sp 1 1)) (sp 2 2) imp
        some ((ss.eraseIdx! 2).set! 1 (.Try r ⟨body.ann, body.val.push imp⟩ hs orelse final))
      | _, _ => none,
    rules := ["unmodelled-syntax"],
    nesting := some "a zero-width import statement inside another statement" },
  { name := "zero_width_import_loads_nothing", source := "import p\nprint(p.q.v)\nfrom p import q\n",
    others := [("p", ""), ("p.q", "v = 1\n")], packages := ["p"],
    change := zeroImport 2 false,
    rules := ["unmodelled-member"],
    nesting := some "p.q: p may bind q to a value other than the module p.q" },
  { name := "zero_width_alias_at_body_end", source := bodyEndImport, others := moduleG,
    change := aliasAtBodyEnd,
    rules := ["unmodelled-syntax"],
    nesting := some "the import alias g has zero width at the end byte of the def statement f" },
  { name := "zero_width_alias_at_next_statement", source := bodyEndImport, others := moduleG,
    change := aliasAtNextStart,
    rules := ["unmodelled-syntax"],
    nesting := some "the import alias g has zero width at the end byte of the def statement f" },
  { name := "zero_width_assignment_target", source := bodyEndAssign,
    change := assignAtBodyEnd,
    rules := ["unmodelled-syntax"],
    nesting := some "the name len has zero width" },
  { name := "zero_width_dict_with_entries", source := "d = {\"k\": 1}\n",
    change := fun ss => match nth ss 0 with
      | some (.Assign ar ts (.Dict _ ks vs) tc) =>
        some #[.Assign ar ts (.Dict (sp 4 4) ks vs) tc]
      | _ => none,
    rules := ["unmodelled-syntax"],
    nesting := some "a dict display has zero width" },
  { name := "zero_width_dict_own_byte", source := "d = {}\n",
    change := fun ss => match nth ss 0 with
      | some (.Assign ar ts (.Dict _ ks vs) tc) =>
        some #[.Assign ar ts (.Dict (sp 5 5) ks vs) tc]
      | _ => none,
    rules := [] }]

/-- The exporter's tree of the text `source`, written as `tmp/name.py`. -/
private meta def parse (py tmp : System.FilePath) (name source : String) :
    IO (Array (stmt SourceRange)) := do
  let f := tmp / s!"{name}.py"
  IO.FS.writeFile f source
  IO.FS.createDirAll (tmp / name)
  let ion ← compilePython py f (tmp / name)
  match StrataPython.readPythonStrataBytes ion.toString
      (← StrataDDM.Util.readBinInputSource ion.toString) with
  | .ok s => pure s
  | .error err => throw <| IO.userError s!"{name}: {err}"

/-- The failure of test `c`, if any. -/
private meta def run (py tmp : System.FilePath) (c : Case) : IO (Option String) := do
  let stmts ← parse py tmp c.name c.source
  let some changed := c.change stmts | return some s!"{c.name}: the change doesn't fit the tree"
  let mut others : Array StrataPython.Admission.Module := #[]
  for (m, src) in c.others do
    others := others.push { name := m, stmts := ← parse py tmp s!"{c.name}_{m}" src, source := src,
                            isPackage := c.packages.contains m }
  let v := StrataPython.Admission.check
    (#[{ name := "__main__", stmts := changed, source := c.source }] ++ others)
  let got := (v.rejections.toList.map (·.rule.id)).eraseDups.mergeSort (· ≤ ·)
  if got != c.rules.mergeSort (· ≤ ·) then
    let messages := v.rejections.toList.map (·.message)
    return some s!"{c.name}: rejected by {got}, expected {c.rules}: {messages}"
  if let some part := c.nesting then
    unless v.rejections.any (fun r => (r.message.splitOn part).length > 1) do
      return some s!"{c.name}: no rejection says \"{part}\": {v.rejections.toList.map (·.message)}"
  return none

#eval withPython fun py => IO.FS.withTempDir fun tmp => do
  let mut failures : Array String := #[]
  for c in cases do
    if let some f ← run py tmp c then failures := failures.push f
  if !failures.isEmpty then
    throw <| IO.userError s!"AdmissionNestingTest: {"\n".intercalate failures.toList}"
  IO.println s!"AdmissionNestingTest: {cases.length}/{cases.length} pass"

end StrataPython.AdmissionNestingTest
