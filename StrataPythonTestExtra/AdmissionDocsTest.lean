/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython.Admission
meta import StrataPythonTest.Dyn.TestUtil

/-! # The admission pass's rules in the docs

docs/PythonToDyn.md §11 lists the admission pass's rules in a block between two markers. The
block must equal `Admission.rulesTable`, which is generated from `Rule.all` and
`AnalysisRule.all`. docs/PyHardInputRestrictions.md ends with the pass's status for each
restriction, in a block that must equal `Admission.restrictionsTable`. The restriction IDs of that
doc's §3 must be exactly `Admission.restrictionIds`, each with a status in `restrictionStatus`.
Every ID that a rule enforces must be one of them, and a rule enforces every ID that its source
names. Each builtin of `Admission.restrictionBuiltins` must be named in the doc's row that it
gives. Set `ADMISSION_UPDATE=1` to rewrite both blocks.
-/

namespace StrataPython.AdmissionDocsTest

open StrataPython.Admission

/-- Check, or with `update` rewrite, the block of `file` between `openMarker` and `closeMarker`
against `table`. Gives the file's text outside the block. -/
private meta def checkBlock (file : System.FilePath) (openMarker closeMarker table : String)
    (update : Bool) : IO String := do
  let text ← IO.FS.readFile file
  let [before, rest] := text.splitOn openMarker
    | throw <| IO.userError s!"{file}: no single `{openMarker.trimAscii}` marker"
  let [block, after] := rest.splitOn closeMarker
    | throw <| IO.userError s!"{file}: no single `{closeMarker}` marker"
  if update then
    IO.FS.writeFile file (before ++ openMarker ++ table ++ closeMarker ++ after)
  else if let some d := StrataPython.Dyn.TestUtil.firstDiff block table then
    throw <| IO.userError s!"{file}: the generated block differs from the code at {d}; run with \
      ADMISSION_UPDATE=1"
  pure (before ++ after)

/-- The restriction IDs that start a row of a table in `text`, e.g. `| CGEN-1 | …`, in order. -/
private meta def rowIds (text : String) : List String :=
  (text.splitOn "\n").filterMap fun line =>
    match line.splitOn "|" with
    | "" :: cell :: _ =>
      let id := cell.trimAscii.toString
      match id.splitOn "-" with
      | [p, n] => if p.length > 0 && p.all Char.isUpper && n.length > 0 && n.all Char.isDigit
        then some id else none
      | _ => none
    | _ => none

#eval show IO Unit from do
  let update := (← IO.getEnv "ADMISSION_UPDATE").isSome
  let _ ← checkBlock ("docs" / "PythonToDyn.md") "<!-- admission rules: generated, do not edit -->\n"
    "<!-- end of admission rules -->" rulesTable update
  let outside ← checkBlock ("docs" / "PyHardInputRestrictions.md")
    "<!-- admission pass status: generated, do not edit -->\n" "<!-- end of admission pass status -->"
    restrictionsTable update
  -- The §3 tables: the rows from "## 3." to "## 4.".
  let section3 := match outside.splitOn "## 3. " with
    | [_, rest] => (rest.splitOn "## 4. ").headD ""
    | _ => ""
  let docIds := rowIds section3
  unless docIds == restrictionIds do
    throw <| IO.userError s!"docs/PyHardInputRestrictions.md §3 has the restriction IDs {docIds}, \
      but restrictionIds is {restrictionIds}"
  for id in restrictionIds do
    if (restrictionStatus id).isNone then
      throw <| IO.userError s!"restrictionStatus gives no status for {id}"
  let named := (Rule.all.flatMap (·.enforces)) ++ (AnalysisRule.all.flatMap (·.enforces))
  for id in named do
    unless restrictionIds.contains id do
      throw <| IO.userError s!"a rule enforces {id}, which docs/PyHardInputRestrictions.md §3 lacks"
  -- A restriction that a rule's source names is one that the rule enforces.
  let sourceIds (source : String) : List String :=
    (source.splitToList (fun c => !(c.isUpper || c.isDigit || c == '-'))).filter
      restrictionIds.contains
  for r in Rule.all do
    for id in sourceIds r.source do
      unless r.enforces.contains id do
        throw <| IO.userError s!"the source of {r.id} names {id}, which its enforces list lacks"
  for r in AnalysisRule.all do
    for id in sourceIds r.source do
      unless r.enforces.contains id do
        throw <| IO.userError s!"the source of {r.id} names {id}, which its enforces list lacks"
  -- Each builtin that `restrictionBuiltins` takes from docs/PyHardInputRestrictions.md is named in
  -- the row it gives, as `b`, `b(…)` or `@b`.
  let lines := outside.splitOn "\n"
  for (b, row) in restrictionBuiltins do
    let some line := lines.find? (·.startsWith s!"| {row} |")
      | throw <| IO.userError s!"docs/PyHardInputRestrictions.md has no row {row}, which restrictionBuiltins gives {b}"
    unless [s!"`{b}`", s!"`{b}(", s!"`@{b}`"].any fun n => (line.splitOn n).length > 1 do
      throw <| IO.userError s!"the row {row} of docs/PyHardInputRestrictions.md doesn't name {b}, which restrictionBuiltins takes from it"
  IO.println "AdmissionDocsTest: the docs list every admission rule and every restriction"

end StrataPython.AdmissionDocsTest
