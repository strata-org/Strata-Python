/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Analysis
public import StrataPython.AstWalk
public import StrataPython.Dyn.Facts
public import StrataPython.Dyn.Shape

/-! # The facts the admission pass hands to the translator

The verdict of each admitted module, and what PyLate v0 found about a module that passes a strict
gate: the possible tags of expressions (`py.hint.tags`), the run-time MRO of classes
(`py.hint.mro`), and the obligations and annotations that all of them assume (`py.hints.assumes`).
docs/PythonToDyn.md ("Facts") describes them. Besides the verdict, they are hints: a later stage
checks a hint before it relies on it.

A PyLate v0 site is keyed by its node's path in the module's AST. `AstWalk.nodes` lists the
nodes of the AST and of `Label.relabel`'s copy in the same order, so zipping the two lists maps
each path to its node.
-/

namespace StrataPython.Admission

open StrataDDM (SourceRange)
open StrataPython (stmt expr)
open Strata.Dyn (Attr AttrValue Const Name)
open StrataPython.Dyn (Facts)

public section

/-- A node of a module: its SourceRange, and for an expression its `ast` class name. -/
structure NodeInfo where
  range : SourceRange
  exprKind : Option String

/-- Each node of `stmts`, by its path in the AST, or `none` if the two walks disagree. -/
def nodeMap (src : PyLateV0.Label.Src) (stmts : Array (stmt SourceRange)) :
    Option (Std.HashMap (List Nat) NodeInfo) := Id.run do
  let ours := AstWalk.nodes stmts
  let pylate := AstWalk.nodes (PyLateV0.Label.relabel src stmts)
  if ours.size != pylate.size then return none
  let mut map : Std.HashMap (List Nat) NodeInfo := {}
  for (a, b) in ours.zip pylate do
    let (path, info) ← match a, b with
      | .stmt s, .stmt t => pure (t.ann.id.path, { range := s.ann, exprKind := none })
      | .expr e, .expr f =>
        if Dyn.Shape.exprKind e != Dyn.Shape.exprKind f then return none
        pure (f.ann.id.path, { range := e.ann, exprKind := some (Dyn.Shape.exprKind e) })
      | _, _ => return none
    if map.contains path then return none
    map := map.insert path info
  return some map

/-- The range of the node at `path` (innermost index first, as in `NodeId.path`), or of its
nearest ancestor that is a node: a synthesized id, such as a chained comparison's pair, is under
the node it was made from. -/
def nearestRange (nodes : Std.HashMap (List Nat) NodeInfo) : List Nat → SourceRange
  | [] => SourceRange.none
  | path@(_ :: rest) => match nodes[path]? with
    | some n => n.range
    | none => nearestRange nodes rest

/-- The `ast` class of the expression at which PyLate v0 records a site of `kind`, for the kinds
that get facts. -/
def siteExprKind : String → Option String
  | "call" => some "Call"
  | "getattr" => some "Attribute"
  | "getitem" => some "Subscript"
  | "binop" => some "BinOp"
  | "unary" => some "UnaryOp"
  | "comparison" | "membership" | "identity" => some "Compare"
  | _ => none

private def str (s : String) : AttrValue := .const (.str s)

private def int (n : Nat) : AttrValue := .const (.int n)

private def record (fs : List (String × AttrValue)) : AttrValue :=
  .record (fs.toArray.map fun (k, v) => (Name.base.str k, v))

/-- `py.admission`: the module's checked rules, by ID, and its unchecked rules, by ID with why.
`models` lists the PySpec model modules that the pass reads (`readsModelOf`), also when there are
none: the verdict holds only for their declarations. For a module that a model value may
reach, `trustingModels` lists the kinds of the trusted assumptions about PySpec models that the
whole verdict rests on (`modelTrustKinds`); for any other module, the key is absent. -/
def admissionAttr (checked : Array String) (unchecked : Array (String × String))
    (trustingModels : List String := []) (models : List String := []) : Attr :=
  (Facts.key ["admission"], record <| [
    ("checked", .list (checked.map fun rule => record [("rule", str rule)])),
    ("unchecked", .list (unchecked.map fun (rule, reason) =>
      record [("rule", str rule), ("reason", str reason)])),
    ("models", .list (models.toArray.map str))] ++
    (if trustingModels.isEmpty then [] else
      [("trustingModels", .list (trustingModels.toArray.map str))]))

/-- The tags of `v`, if it has a value and every tag is one a fact can state. -/
def factTags (v : PyLateV0.AbsVal) : Option (List String) :=
  if v.tags.isEmpty || v.tags.any (fun t => t matches .tany | .tunbound | .tuninit | .tmissing)
  then none
  else some ((v.tags.map PyLateV0.Tag.render).mergeSort (· ≤ ·))

/-- The facts of module `stmts`, whose verdict is `checked` and `unchecked`, with `trustingModels`
for the trusted assumptions about PySpec models and `models` for the model modules that the pass
got, from PyLate v0's `run` on it. Every admitted
module gets `py.admission`. The hints come only from a run that finished within its budget,
with no site without states, no unanalysed function and a state at every statement that CPython
may run, on a module that no other program module imports, that no model value may reach
(`modelValues`, when the verdict lists `model-special-methods` as unchecked), and whose
obligations are all of kinds under which facts stand. So no hint states the type of a value that
a model gives. -/
def factsOf (source : String) (stmts : Array (stmt SourceRange)) (imported : Bool)
    (run : PyLateRun) (checked : Array String) (unchecked : Array (String × String))
    (trustingModels : List String := []) (modelValues : Bool := false)
    (models : List String := []) : Facts :=
  let admission := admissionAttr checked unchecked trustingModels models
  let onlyVerdict : Facts := { module := #[admission] }
  match run with
  | .ran obligations [] [] [] details =>
    if imported || modelValues || !obligations.all (factsStandUnder ·.kind) then onlyVerdict else
    match nodeMap (PyLateV0.Label.Src.of source) stmts with
    | none => onlyVerdict
    | some nodes =>
      let rangeOfNode (id : PyLateV0.NodeId) : SourceRange := nearestRange nodes id.path
      let assumes : Attr := (Facts.key ["hints", "assumes"], record [
        ("obligations", .list (details.obligations.map fun (node, kind, detail) =>
          let r := rangeOfNode node
          record [("kind", str kind), ("start", int r.start.byteIdx),
            ("stop", int r.stop.byteIdx), ("detail", str detail)])),
        ("annotations", .list (details.roots.map str))])
      let exprs := details.sites.foldl (init := {}) fun (acc : Std.HashMap (Nat × Nat × String) (Array Attr)) site =>
        match siteExprKind site.kind, nodes[site.node.path]?, factTags site.value with
        | some k, some n, some tags =>
          if n.exprKind != some k then acc
          else acc.insert (n.range.start.byteIdx, n.range.stop.byteIdx, k)
            #[(Facts.key ["hint", "tags"], .list (tags.toArray.map str))]
        | _, _, _ => acc
      let classStmts := stmts.filterMap fun
        | .ClassDef r ⟨_, n⟩ .. => some (n, r)
        | _ => none
      let classes := details.mros.foldl (init := {}) fun (acc : Std.HashMap (Nat × Nat) (Array Attr)) (n, mro) =>
        match classStmts.find? (·.1 == n) with
        | some (_, r) => acc.insert (r.start.byteIdx, r.stop.byteIdx)
            #[(Facts.key ["hint", "mro"], .list (mro.toArray.map str))]
        | none => acc
      { module := #[admission, assumes], exprs, classes }
  | _ => onlyVerdict

end

end StrataPython.Admission
