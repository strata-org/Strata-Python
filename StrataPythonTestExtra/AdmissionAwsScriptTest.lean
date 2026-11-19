/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPython.Admission
meta import StrataPython.Admission.AwsScript
meta import StrataPython.Specs
meta import StrataPython.ReadPython
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # The admission rules for scripts that call AWS through `call_boto3`

Each program of `StrataPythonTest/Admission/aws_scripts/` is a script as the call rewrite leaves
it, or a script that tries a construct that the rules must reject. The test runs both checks on it,
as module `__main__`, with the PySpec models of `StrataPythonTest/Admission/aws_scripts_models/`: a
stand-in for the models of the AWS operations that the rewrite imports, and a task model with
`report` and `report_unavailable`. The golden, `StrataPythonTest/Admission/aws_scripts.expected`,
pins each check's verdict: `admit`, or the line and rule ID of each rejection, so a change of the
admission pass that admits one of these scripts fails the test. A script with the rewrite's import,
`from _pyhard_aws import …`, must get the same verdicts, at the same lines, when the nodes that the
rewrite inserts (that import, and each `params={}` that ends a rewritten call) have the ranges that
the rewrite gives them (`rewriteRanges`); the golden marks each such script with `rewritten: same`,
and with the number of `params={}` that moved, if any. For a few scripts, the test also checks the
AWS rules' messages (`pinnedMessages`). Set `ADMISSION_UPDATE=1` to rewrite the golden.

The golden holds CPython 3.12's verdicts, e.g. CPython 3.11 can't parse type parameters. So the test
runs with CPython 3.12 and fails without it; `SKIP_PYTHON_TESTS=1` skips it.
-/

namespace StrataPython.AdmissionAwsScriptTest
open StrataPython
open StrataPython.Dyn.TestUtil (compilePython)

private meta def testDir : System.FilePath := "StrataPythonTest/Admission/aws_scripts"
private meta def modelDir : System.FilePath := "StrataPythonTest/Admission/aws_scripts_models"
private meta def golden : System.FilePath := "StrataPythonTest/Admission/aws_scripts.expected"

/-- The line of the byte offset `b` of `src`, from 1. -/
private meta def lineOf (src : String) (b : Nat) : Nat :=
  ((src.toUTF8.extract 0 b).toList.filter (· == 10)).length + 1

/-- The start bytes of each `params={}` that ends a call of a `_pyhard_call_` function in `stmts`,
in source order: the keyword's, then its empty dict's. The call rewrite appends such a keyword when
the script passes no params. -/
private meta def appendedParams (stmts : Array (StrataPython.stmt StrataDDM.SourceRange)) :
    Array (Nat × Nat) :=
  let found := (AstWalk.nodes stmts).filterMap fun (n : AstWalk.Node StrataDDM.SourceRange) =>
    match n with
    | .expr (.Call _ (.Name _ f _) _ kws) =>
      if !f.val.startsWith "_pyhard_call_" then none else
      match kws.val.back? with
      | some (.mk_keyword a arg (.Dict d ks vs)) =>
        if arg.val.map (·.val) == some "params" && ks.val.isEmpty && vs.val.isEmpty then
          some (a.start.byteIdx, d.start.byteIdx)
        else none
      | _ => none
    | _ => none
  found.qsort (·.1 < ·.1)

/-- `stmts` with the ranges that the call rewrite gives the nodes that it inserts, if one of the
imports that start `stmts` is `from _pyhard_aws import …`: zero-width ranges at the first free byte
offsets of `source`, first the import statement, then its aliases in order, then each `params={}`
of `appendedParams`, its keyword and then its dict. A byte offset is free if no node of the other
statements, other than the `params={}` nodes, starts there and it isn't a UTF-8 continuation byte.
A `params={}` that the script wrote itself keeps its range in the rewrite, so moving it here gives a
second tree with the same nodes that must get the same verdicts. The result also gives the number
of `params={}` that moved. It is an error if the generic AST can't be read back, or if a
`params={}` isn't found at its new range afterwards. -/
private meta def rewriteRanges (source : String) (stmts : Array (StrataPython.stmt StrataDDM.SourceRange)) :
    Except String (Option (Array (StrataPython.stmt StrataDDM.SourceRange) × Nat)) :=
  let isRewriteImport : StrataPython.stmt StrataDDM.SourceRange → Bool
    | .ImportFrom _ m .. => m.val.map (·.val) == some "_pyhard_aws"
    | _ => false
  match stmts.findIdx? isRewriteImport with
  | none => .ok none
  | some j =>
  -- The rewrite inserts its import among the module's first imports.
  if !(stmts.extract 0 j).all Admission.AwsScript.isImport then .ok none else
  match stmts[j]? with
  | some (StrataPython.stmt.ImportFrom _ _ names level) =>
    let rest := stmts.extract 0 j ++ stmts.extract (j + 1)
    let params := appendedParams rest
    let starts : Std.HashSet Nat :=
      ((AstWalk.nodes rest).map (fun (n : AstWalk.Node StrataDDM.SourceRange) => match n with
        | .stmt s => s.ann.start.byteIdx
        | .expr e => e.ann.start.byteIdx) ++
       (AstWalk.identifiers rest).map (fun (p : String × StrataDDM.SourceRange) => p.2.start.byteIdx)).foldl (·.insert ·) {}
    let starts := params.foldl (fun s (k, d) => (s.erase k).erase d) starts
    let bytes := source.toUTF8
    let free := (List.range bytes.size).filter fun b =>
      !starts.contains b && (bytes[b]?.map (fun c => c &&& 0xC0 != 0x80)).getD false
    let freeAt (i : Nat) : StrataDDM.SourceRange := let b := free.getD i 0; ⟨⟨b⟩, ⟨b⟩⟩
    let r := freeAt 0
    let aliases := names.val.zipIdx.map fun
      | (.mk_alias _ n asName, i) => StrataPython.alias.mk_alias (freeAt (i + 1)) ⟨freeAt (i + 1), n.val⟩ asName
    -- Every range that starts where a `params={}` keyword or its dict starts moves to its new
    -- range, through the generic AST, whose `mapAnn` reaches every node.
    let first := names.val.size + 1
    let target : Std.HashMap Nat StrataDDM.SourceRange := params.zipIdx.foldl
      (fun m ((k, d), i) => (m.insert k (freeAt (first + 2 * i))).insert d (freeAt (first + 2 * i + 1))) {}
    let move (a : StrataDDM.SourceRange) : StrataDDM.SourceRange := (target.get? a.start.byteIdx).getD a
    let moved? : Except String (Array (StrataPython.stmt StrataDDM.SourceRange)) :=
      if params.isEmpty then .ok stmts
      else stmts.mapM fun s => match StrataPython.stmt.ofAst (s.toAst.mapAnn move) with
        | .ok s' => .ok s'
        | .error e => .error s!"the generic AST with the moved params can't be read back: {e}"
    match moved? with
    | .error e => .error e
    | .ok moved =>
      -- Each `params={}` is found again, at its new start bytes.
      let expected := (params.zipIdx.map fun (_, i) =>
        ((freeAt (first + 2 * i)).start.byteIdx, (freeAt (first + 2 * i + 1)).start.byteIdx))
      let found := appendedParams (moved.extract 0 j ++ moved.extract (j + 1))
      if found != expected then
        .error s!"the params=\{} moved to {found}, not to the rewrite's ranges {expected}"
      else
        .ok (some (moved.set! j (.ImportFrom r ⟨r, some ⟨r, "_pyhard_aws"⟩⟩ ⟨r, aliases⟩ level), params.size))
  | _ => .ok none

/-- The messages of the AWS rules' rejections of a few scripts, so that the reason and the suggested
change that a rejection gives are pinned: a module docstring, and each kind of node that a helper
mustn't hold. The golden pins only the lines and rule IDs. -/
private meta def pinnedMessages : List (String × List String) := [
  ("shape_docstring.py", ["a module docstring: a script starts with its imports; write the text as a comment"]),
  ("shape_helper_annassign_body.py", ["an annotated assignment inside a helper: the rules keep annotations out of a helper; drop the annotation"]),
  ("shape_helper_genexp_in_helper.py", ["a generator expression inside a helper: the translator lowers generator expressions only in loop invariants; use a list comprehension"]),
  ("shape_helper_lambda.py", ["a def or lambda inside a helper: it runs as a function of its own, which the inlining stage refuses; write its code in the helper's body"]),
  ("shape_helper_loop_for.py", ["a for or while loop inside a helper: the inlining stage refuses a helper with a loop; put the loop in main, or use a comprehension"]),
  ("shape_helper_loop_while.py", ["a for or while loop inside a helper: the inlining stage refuses a helper with a loop; put the loop in main, or use a comprehension"]),
  ("shape_helper_nested_class.py", ["a class inside a helper: its body runs as a function of its own, which the inlining stage refuses; use dicts or plain values instead"]),
  ("shape_helper_nested_def.py", ["a def or lambda inside a helper: it runs as a function of its own, which the inlining stage refuses; write its code in the helper's body"]),
  ("shape_helper_type_alias.py", ["a type alias inside a helper: the admission pass rejects type statements; drop the alias"])]

/-- A verdict as the golden writes it: `admit`, or each rejection's line and rule ID, once. -/
private meta def verdictText (src : String) (rs : List (Nat × String)) : String :=
  if rs.isEmpty then "admit"
  else ", ".intercalate ((rs.map fun (b, id) => s!"L{lineOf src b} {id}").eraseDups)

#eval withPythonVersions 12 12 fun pythonCmd => IO.FS.withTempFile fun _ dialectFile => IO.FS.withTempDir fun tmp => do
  IO.FS.writeBinFile dialectFile StrataPython.Python.toIon
  let root ← IO.currentDir
  let modelFiles := ((← (root / modelDir).readDir).filter (·.path.extension == some "py")).map
    (·.fileName) |>.qsort (· < ·)
  let mut inputs : Array Admission.Model.ModelInput := #[]
  for f in modelFiles do
    let m := (f.dropEnd 3).toString
    match ← Specs.translateFile (pythonCmd := toString pythonCmd) (dialectFile := dialectFile)
        (strataDir := tmp / "strata") (pythonFile := root / modelDir / f) (searchPath := root / modelDir)
        (ModuleName.ofString! m) |>.toBaseIO with
    | .ok (sigs, _) => inputs := inputs.push { module := ModuleName.ofString! m, version := none, sigs }
    | .error e => throw <| IO.userError s!"PySpec can't translate the model {m}: {e}"
  let progs := ((← (root / testDir).readDir).filter (·.path.extension == some "py")).map
    (·.fileName) |>.qsort (· < ·)
  let mut lines : Array String := #[]
  let mut rewritten := 0
  let mut mismatches : Array String := #[]
  for (p, i) in progs.zipIdx do
    let d := tmp / toString i
    IO.FS.createDirAll d
    let ion ← compilePython pythonCmd (root / testDir / p) d
    let bytes ← StrataDDM.Util.readBinInputSource ion.toString
    let stmts ← match StrataPython.readPythonStrataBytes ion.toString bytes with
      | .ok s => pure s
      | .error e => throw <| IO.userError s!"{p}: {e}"
    let source ← IO.FS.readFile (root / testDir / p)
    let v := Admission.check #[{ name := "__main__", stmts, isPackage := false, source }] inputs
    let aws := Admission.AwsScript.check stmts
    let admission := verdictText source
      (v.rejections.toList.map fun r => (r.range.start.byteIdx, r.rule.id))
    let rules := verdictText source (aws.toList.map fun r => (r.range.start.byteIdx, r.rule.id))
    if let some ms := pinnedMessages.lookup p then
      let got := aws.toList.map (·.message)
      unless got == ms do
        mismatches := mismatches.push s!"{p}: the AWS rules' messages are {got}, not {ms}"
    let mut line := s!"{p} | admission: {admission} | aws: {rules}"
    -- The same tree with the inserted nodes' ranges as the call rewrite writes them gets the
    -- same verdicts, at the same lines.
    let rewrite ← match rewriteRanges source stmts with
      | .ok r => pure r
      | .error e => throw <| IO.userError s!"{p}: {e}"
    if let some (stmts', moved) := rewrite then
      let v' := Admission.check #[{ name := "__main__", stmts := stmts', isPackage := false, source }] inputs
      let aws' := Admission.AwsScript.check stmts'
      let admission' := verdictText source
        (v'.rejections.toList.map fun r => (r.range.start.byteIdx, r.rule.id))
      let rules' := verdictText source (aws'.toList.map fun r => (r.range.start.byteIdx, r.rule.id))
      if admission' == admission && rules' == rules then
        rewritten := rewritten + 1
        line := line ++ " | rewritten: same" ++ (if moved > 0 then s!", params moved: {moved}" else "")
      else mismatches :=
        mismatches.push s!"{p}: with the rewrite's ranges, admission: {admission'} | aws: {rules'}"
    lines := lines.push line
  for (p, _) in pinnedMessages do
    unless progs.contains p do
      mismatches := mismatches.push s!"{p}: a script of pinnedMessages that isn't in {testDir}"
  let text := "\n".intercalate lines.toList ++ "\n"
  if (← IO.getEnv "ADMISSION_UPDATE").isSome then
    IO.FS.writeFile golden text
  else
    let expected ← IO.FS.readFile golden
    unless expected == text do
      let diff := lines.toList.filter fun l => !(expected.splitOn "\n").contains l
      throw <| IO.userError s!"{golden} differs: {diff}"
  unless mismatches.isEmpty do
    throw <| IO.userError ("\n".intercalate mismatches.toList)
  IO.println s!"AdmissionAwsScriptTest: {progs.size} scripts match the golden, {rewritten} also with the rewrite's ranges"

end StrataPython.AdmissionAwsScriptTest
