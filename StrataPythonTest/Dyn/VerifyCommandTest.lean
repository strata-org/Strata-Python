/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.Cli
-- Core's metadata and the report run as compiled code below.
meta import StrataPython.Dyn.Verify.Cli
meta import Strata.Languages.Core
-- For `PyTranslate.moduleNameOf`.
import all StrataPython.Dyn.Translate

set_option autoImplicit false

/-! # The verify command's pieces that need no Python and no solver

- The labels of Strata's checks of a callee's `requires` at a call, and the sites of Core metadata.
- The obligations of Strata's results: each one's id is its result's label, and two results with
  one label give two obligations with that id.
- The class of a result by its label (a recorded callee's `requires`, a checked `ensures`, a recorded
  assertion, and an unrecorded callee's or a loop cut's label as unknown), and the kind, property and
  provenance of a `requires`'s and an `ensures`'s obligation.
- The time limit of each query, and the solver's version that the run requires.
- A report's `runtime.sha256` and `pyhard` are null without a manifest and a build identity, and
  its solver is named by the solver's file name.
- The attributes of admission, which the lowering doesn't get.
- PyHard's identity of its build: the program behind the loader's command line, `find`'s entries,
  its loop messages, the cache's text, and a folder's ancestors.
- A module's dotted name is the module string that it was split from, and a callee of the module
  `_` finds its function in the function table.
- This build's lowering states nothing, and the `verify` command's own flags parser refuses `--help`,
  a flag without a value, an unknown or repeated flag and an argument that isn't a flag. -/

namespace StrataPython.Dyn.VerifyCommandTest

open Strata.Dyn Strata.Dyn.Verify StrataPython.Dyn StrataPython.Dyn.Verify

/-! ## Labels and sites -/

#guard callElimPrefix == "$__callElimAssert_"
#guard requiresLabelOf "$__callElimAssert_f_pre_2" == some "f_pre"
#guard requiresLabelOf "$__callElimAssert_requires_10" == some "requires"
#guard requiresLabelOf "$__callElimAssert_pre" == none
#guard requiresLabelOf "$__callElimAssert_pre_x" == none
#guard requiresLabelOf "callElimAssert_f_pre_2" == none
#guard requiresLabelOf "f_pre_2" == none
#guard siteOfMd (Imperative.MetaData.ofSourceRange (.file "__main__") { start := ⟨3⟩, stop := ⟨9⟩ }) ==
  some { module := "__main__", start := 3, stop := 9 }
#guard siteOfMd #[] == none

/-! ## Obligations by Strata's labels -/

/-- A result of Strata with the label `l` and no answer. -/
private def resultOf (l : String) : Core.VCResult :=
  { obligation := { label := l, property := .assert, assumptions := [], obligation := Imperative.HasBool.tt, metadata := #[] },
    outcome := .error (.solverCrash "") }

/-- The obligations of results with the labels `ls`, each without a record. -/
private def obligationsFor (ls : List String) : Array Obligation :=
  (obligationsOf (fun _ _ _ => none) (ls.map fun l => (resultOf l, ResultClass.unknown)).toArray).1

#guard (obligationsFor ["a", "b"]).map (·.id) == #["a", "b"]
#guard (obligationsFor ["a", "a"]).map (·.id) == #["a", "a"]
-- A result without a record is one of PyHard's own checks, and its verdict is unknown.
#guard (obligationsFor ["a"]).map (fun o => (o.kind, o.verdict)) == #[(.fault, .unknown)]

/-- The class of a result, as a word. -/
private def className : ResultClass → String
  | .requires c _ i => s!"requires {c.function} {i}"
  | .ensures c _ i => s!"ensures {c.function} {i}"
  | .assert _ => "assert"
  | .unknown => "unknown"

/-- A lowering's records: the callee `m.f`, with one checked `requires`, `f_pre`, and one checked
`ensures`, `f_post`; and the assertion `a`. -/
private def recorded : Lowered :=
  { program := { decls := [] }, asserts := Std.HashMap.ofList [("a", { provenance := .raise })],
    procedures := Std.HashMap.ofList [({ module := "m", function := "f" },
      { requires := #[{ label := "f_pre" }], ensures := #[{ label := "f_post" }] })] }

/-- The class of a result with the label `l`, under `recorded`. -/
private def classOfLabel (l : String) : String :=
  let (rq, en) := clauseTables recorded
  className (classOf rq en recorded (resultOf l))

#guard classOfLabel "$__callElimAssert_f_pre_3" == "requires f 0"
#guard classOfLabel "f_post" == "ensures f 0"
#guard classOfLabel "a" == "assert"
-- A label that matches no record, e.g. an unrecorded callee's or a loop cut's check, is unknown.
#guard classOfLabel "$__callElimAssert_g_pre_1" == "unknown"
#guard classOfLabel "$__cfgLoopElimAssert_entry_h_0" == "unknown"

/-- The obligations of a `requires` and an `ensures` of `recorded`, with each property from a stub. -/
private def tagged : Array Obligation × Provenances :=
  let (rq, en) := clauseTables recorded
  obligationsOf (fun c ens i => some s!"{c.function} {ens} {i}")
    (#["$__callElimAssert_f_pre_3", "f_post"].map fun l => (resultOf l, classOf rq en recorded (resultOf l)))

-- Each gets its kind, its property from `tagOf`, and its provenance with its callee and position.
#guard tagged.1.map (fun o => (o.kind, o.property)) ==
  #[(.precondition, some "f false 0"), (.postcondition, some "f true 0")]
#guard (tagged.2["$__callElimAssert_f_pre_3"]?).map (fun | .requires c cl => (c.function, cl.position) | _ => ("", 9)) ==
  some ("f", 0)
#guard (tagged.2["f_post"]?).map (fun | .ensures c cl => (c.function, cl.position) | _ => ("", 9)) == some ("f", 0)

/-! ## The time limit and the solver -/

#guard queryLimit 120000 == 5
#guard queryLimit 3500 == 3
#guard queryLimit 400 == 1
#guard queryLimit 0 == 1
#guard isTrustedZ3 "Z3 version 4.12.6 - 64 bit"
#guard !isTrustedZ3 "Z3 version 4.13.0 - 64 bit"
#guard !isTrustedZ3 ""
#guard !isTrustedZ3 "cvc5 version 1.3.1"

/-! ## The report's fields without a manifest or a build identity -/

/-- The report of an empty run without a manifest's or the build's hash. -/
private def bareReport : String :=
  let ctx : Context :=
    { profile := emptyProfile, filename := "t.py", sourceSha256 := none, runtimeName := "x/1",
      runtimeSha256 := none, pyhard := none, solver := solverOf "/opt/z3/bin/z3" "Z3 version 4.12.6" 5 }
  reportText ctx {}

#guard (bareReport.splitOn "\"runtime\":{\"name\":\"x/1\",\"sha256\":null}").length == 2
#guard (bareReport.splitOn "\"pyhard\":null").length == 2
-- The solver is named by its file name, so that no folder of the host reaches the report.
#guard (bareReport.splitOn "\"name\":\"z3\",\"timeoutSeconds\":5").length == 2

/-! ## Admission's attributes -/

#guard isAdmissionKey (Facts.key ["admission"])
#guard isAdmissionKey (Facts.key ["hint", "tags"])
#guard isAdmissionKey (Facts.key ["hint", "mro"])
#guard isAdmissionKey (Facts.key ["hints", "assumes"])
#guard !isAdmissionKey (Facts.key ["fields"])
#guard !isAdmissionKey (Facts.key ["loops"])
#guard !isAdmissionKey (Facts.key ["admissions"])

/-! ## PyHard's identity of its build -/

#guard BuildHash.cmdlineArgs "a\x00--library-path\x00L\x00b\x00x\x00".toUTF8 == ["a", "--library-path", "L", "b", "x"]
#guard (BuildHash.programOf "/lib64/ld-linux-x86-64.so.2"
    ["/r/bin/pydyn", "--library-path", "/r/lib", "/r/bin/pydyn.orig", "verify"]).toOption ==
  some ((⟨"/r/bin/pydyn.orig"⟩ : System.FilePath), some (⟨"/r/bin/pydyn"⟩ : System.FilePath))
#guard (BuildHash.programOf "/lib64/ld-linux-x86-64.so.2" ["/r/bin/pydyn", "/r/bin/pydyn.orig"]) matches .error _
#guard (BuildHash.programOf "/r/.lake/build/bin/pydyn" ["pydyn", "verify"]).toOption ==
  some ((⟨"/r/.lake/build/bin/pydyn"⟩ : System.FilePath), none)
#guard ((BuildHash.parseFind "f\t66305\t12\t5\t17.25\t18.5\ta/b.py\x00d\t66305\t11\t4\t1.0\t2.0\ta\x00").toOption.map
    (·.toList.map fun s => (s.type, s.key, s.ctime, s.rel))) ==
  some [("f", "66305:12:5:17.25:18.5", 18, "a/b.py"), ("d", "66305:11:4:1.0:2.0", 2, "a")]
#guard (BuildHash.parseFind "f\t1\t2\ta\x00") matches .error _
#guard ((BuildHash.parseFind "f\t1\t2\t3\t4.0\t5.0\ta\tb.py\x00").toOption.map (·.toList.map (·.rel))) ==
  some ["a\tb.py"]
#guard BuildHash.onlyLoops "find: File system loop detected; './a/up' is part of the same file system loop as './a'.\n"
#guard !BuildHash.onlyLoops "find: './b': Permission denied\n"
#guard BuildHash.onlyLoops ""
#guard BuildHash.ancestors "a/b/c.py" == ["a", "a/b"]
-- The query of `sys.executable` runs isolated, without the site module, and reads and writes no
-- bytecode.
#guard BuildHash.executableQueryArgs ==
  #["-I", "-S", "-B", "-X", "pycache_prefix=/dev/null/no-bytecode", "-c", "import sys; sys.stdout.write(sys.executable)"]
#guard BuildHash.ancestors "c.py" == []
#guard (BuildHash.parseCache (BuildHash.cacheText (Std.HashMap.ofList [("k1", "".pushn 'a' 64), ("k0", "".pushn 'b' 64)]))).toList.length == 2
#guard BuildHash.cacheText (Std.HashMap.ofList [("k1", "".pushn 'a' 64), ("k0", "".pushn 'b' 64)]) ==
  s!"k0 {"".pushn 'b' 64}\nk1 {"".pushn 'a' 64}\n"
#guard (BuildHash.parseCache "k short\nbad line here\n").isEmpty

/-! ## The function table

The dotted name of a module string split at each `.` is that string, and a callee of the module
`_` finds its function in `funcTable`. -/

def moduleStrings : List String := ["", "_", "a", "a.b", "a..b", "a.1", "__main__", "boto3.s3"]
#guard moduleStrings.all fun s => Build.nameText (PyTranslate.moduleNameOf s) == s
#guard moduleStrings.all fun s => Build.nameText (PySpec.dottedName s) == s

/-- The module `_`, with one function, `_.f`, that returns 0. -/
def underscoreModule : Except String (Module Py.env Info) := do
  let f ← (Build.build (env := Py.env) (PySpec.qualified "_" ["f"]) Base.Int {} do
    let _ ← Build.Raw.startFreshBlock #[] "entry"
    let z ← Build.emitConst (.str .base "z") (.int 0)
    Build.finishBlock (.ret {} z)).mapError fun _ => "not built"
  (Module.ofChecked (PyTranslate.moduleNameOf "_") #[f] {}).mapError fun _ => "not well formed"

-- The callee `_.f` finds its function.
#guard match underscoreModule with
  | .ok m => (findFunc (funcTable #[m]) { module := "_", function := "f" }).map (·.name) ==
      some (PySpec.qualified "_" ["f"])
  | .error _ => false

/-! ## The lowering and the command line -/

#guard noLowering.checksTags == false
#guard noLowering.run.isNone
#guard (parseVerifyArgs ["--runtimes", "R", "--python=P", "--python-path", "a:b"]).toOption ==
  some [("runtimes", "R"), ("python", "P"), ("python-path", "a:b")]
#guard (parseVerifyArgs []).toOption == some []
#guard (parseVerifyArgs ["--help"]) matches .error _
#guard (parseVerifyArgs ["--runtimes", "R", "--solver"]) matches .error _
#guard (parseVerifyArgs ["--runtimes", "--python", "P"]) matches .error _
#guard (parseVerifyArgs ["--fast"]) matches .error _
#guard (parseVerifyArgs ["--runtimes", "R", "--runtimes", "S"]) matches .error _
#guard (parseVerifyArgs ["extra"]) matches .error _

end StrataPython.Dyn.VerifyCommandTest
