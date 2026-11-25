/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Verify.RuleUProps
meta import StrataPython.Dyn.Verify.RuleUProps

set_option autoImplicit false

/-! # Rule U: the entries and the rules they leave uncovered

On evidence that clears every rule (with test values for the lowering's statement and the
comprehension-effects check's count), each change of one evidence value blocks exactly the entries
that read it, as the table of entries says. Rule U on admission's verdicts: every rule cleared,
none cleared without a passing run of the rule set for scripts that call AWS, a rule that the
verdict doesn't list, a checked rule, and another module's rule. The lowering's statement is false
in this build. The facts of the models on hand-made signatures, and the premises on hand-made
manifests. `StrataPythonTestExtra/VerifyRuleUTest.lean` checks the walk on trees that CPython
parses. -/

namespace StrataPython.Dyn.VerifyRuleUTest

open StrataDDM (SourceRange)
open Strata.Dyn.Verify StrataPython.Dyn.Verify StrataPython.Dyn.Verify.RuleU
open StrataPython.Admission (AnalysisRule)

/-! ## The entries -/

/-- The facts of a script that every syntactic test clears, with two comprehensions. -/
def clean : ScriptFacts := { ScriptFacts.empty with comprehensions := 2 }

/-- Evidence that clears every rule, with test values for the lowering and the
comprehension-effects check. -/
def full : Evidence :=
  { aws := some #[], walk := clean, models := { noClass := true, taskReturnsNone := true },
    premises := [("model-frames", "model-frames"), ("answer-values", "model-values")],
    lowering := true, compEffects := some 2 }

/-- The ids of the rules that no entry clears on `ev`, in the entries' order. -/
def blocked (ev : Evidence) : List String :=
  entries.filterMap fun e => if (e.clears ev).isNone then some e.rule.id else none

-- One entry per analysis-based rule, in the order of `AnalysisRule.all`.
#guard entries.map (·.rule) == AnalysisRule.all
-- The roles that the entries name are roles of the manifest's premises. No entry needs the third role,
-- "runtime-files", which is the premise that the runtime's folder stays as the check saw it: `full`
-- above doesn't map it, and the guard below shows that no entry is blocked.
#guard roleSentences.map (·.1) == [modelFramesRole, answerValuesRole, "runtime-files"]
-- The lowering of this build states nothing, so the evidence of a run says false.
#guard loweringChecksTags == false

#guard blocked full == []

/-- A rejection of the rule set for scripts that call AWS. -/
def rejection : Admission.AwsScript.Rejection :=
  { rule := .scriptShape, message := "a class", range := SourceRange.none }

-- Without a passing run of the rule set for scripts that call AWS, no entry clears its rule.
#guard blocked { full with aws := none } == AnalysisRule.all.map (·.id)
#guard blocked { full with aws := some #[rejection] } == AnalysisRule.all.map (·.id)

-- Each fact of the walk blocks exactly the entries that read it.
#guard blocked { full with walk := { clean with attrWrites := true } } ==
  ["first-write-after-init", "class-member-write", "instance-kind-change", "model-special-methods",
   "model-callbacks"]
#guard blocked { full with walk := { clean with keyChanges := true } } ==
  ["mutation-during-iteration", "typed-dict-shape", "nan-key", "comprehension-effects",
   "model-special-methods", "model-callbacks"]
#guard blocked { full with walk := { clean with methodArgs := false } } ==
  ["comprehension-effects", "model-callbacks"]
#guard blocked { full with walk := { clean with callees := false } } == ["model-callbacks"]
#guard blocked { full with walk := { clean with starredTargets := true } } == ["starred-source"]
#guard blocked { full with walk := { clean with classDefs := true } } ==
  ["getitem-iteration", "class-member-write"]
#guard blocked { full with walk := { clean with setBuilders := true } } == ["nan-key"]
#guard blocked { full with walk := { clean with exceptNames := true } } == ["model-special-methods"]

-- The comprehension-effects check must have cleared exactly the tree's comprehensions.
#guard blocked { full with walk := { clean with comprehensions := 3 } } == ["comprehension-effects"]
#guard blocked { full with compEffects := some 1 } == ["comprehension-effects"]
#guard blocked { full with compEffects := none } == ["comprehension-effects"]
#guard blocked { full with walk := { clean with comprehensions := 0 }, compEffects := some 0 } == []

-- The lowering's statement, the premises and the models.
#guard blocked { full with lowering := false } == ["nan-key", "comprehension-effects", "model-special-methods"]
#guard blocked { full with premises := [("answer-values", "model-values")] } ==
  ["mutation-during-iteration", "comprehension-effects"]
#guard blocked { full with premises := [("model-frames", "model-frames")] } ==
  ["getitem-iteration", "nan-key", "comprehension-effects", "model-special-methods"]
#guard blocked { full with premises := [] } ==
  ["mutation-during-iteration", "getitem-iteration", "nan-key", "comprehension-effects", "model-special-methods"]
#guard blocked { full with models := { noClass := false, taskReturnsNone := true } } ==
  ["getitem-iteration", "model-special-methods"]
#guard blocked { full with models := { noClass := true, taskReturnsNone := false } } ==
  ["model-special-methods"]

-- A clearance names its rule and holds the evidence values that its entry read.
#guard clearance .mutationDuringIteration full == some
  { entry := "mutation-during-iteration",
    read := [("aws", "0 rejections"), ("keyChanges", "false"), ("premise model-frames", "model-frames")] }
#guard clearance .comprehensionEffects full == some
  { entry := "comprehension-effects",
    read := [("aws", "0 rejections"), ("lowering", "true"), ("compEffects", "2 of 2"), ("keyChanges", "false"),
             ("methodArgs", "true"), ("premise model-frames", "model-frames"),
             ("premise answer-values", "model-values")] }
#guard clearance .getitemIteration full == some
  { entry := "getitem-iteration",
    read := [("aws", "0 rejections"), ("classDefs", "false"), ("models.noClass", "true"),
             ("premise answer-values", "model-values")] }
#guard clearance .computedAttributeName { full with aws := none } == none

/-! ## Rule U on admission's verdicts -/

/-- A verdict that leaves every rule unchecked for the script, and `others` for other modules. -/
def verdict (others : Array Admission.Unchecked := #[]) (checked : Array Admission.Checked := #[]) :
    Admission.Verdict :=
  { rejections := #[], checked,
    unchecked := AnalysisRule.all.toArray.map (fun r => { module := scriptModule, rule := r, reason := "x" }) ++
      others }

/-- The rules of `us`, each as module:rule. -/
def pairs (us : Array UncoveredRule) : List String := us.toList.map fun u => s!"{u.module}:{u.rule}"

#guard (uncoveredRules (verdict) full).isEmpty
#guard (uncoveredRules (verdict) { full with aws := none }).toList.map (·.rule) ==
  AnalysisRule.all.map (·.id)
#guard pairs (uncoveredRules (verdict) { full with lowering := false }) ==
  ["__main__:nan-key", "__main__:comprehension-effects", "__main__:model-special-methods"]
-- A rule that the verdict lists neither as checked nor as unchecked is uncovered too.
#guard (uncoveredRules { rejections := #[], unchecked := #[] } { full with aws := none }).size == 12
-- A rule that admission checked for the script isn't listed.
#guard (uncoveredRules (verdict (checked := #[{ module := scriptModule, rule := .modelCallbacks }]))
  { full with aws := none }).toList.map (·.rule) ==
  (AnalysisRule.all.filter (· != .modelCallbacks)).map (·.id)
-- Only `__main__` has entries: another module's unchecked rule stays.
#guard pairs (uncoveredRules (verdict #[{ module := "helpers", rule := .nanKey, reason := "x" }]) full) ==
  ["helpers:nan-key"]
-- The evidence of a run in this build: no lowering and no comprehension-effects check.
#guard pairs (uncoveredRules (verdict) { full with lowering := loweringChecksTags, compEffects := none }) ==
  ["__main__:nan-key", "__main__:comprehension-effects", "__main__:model-special-methods"]

/-! ## The models -/

/-- A function of a model that returns `ret`. -/
def fn (name : String) (ret : Specs.SpecType) : Specs.Signature :=
  .functionDecl { loc := .none, nameLoc := .none, name, args := { args := #[], kwonly := #[] },
                  returnType := ret, isOverload := false, preconditions := #[], postconditions := #[] }

/-- A model class with the bases `bases`. -/
def cls (bases : Array PythonIdent) : Specs.Signature :=
  .classDef { loc := .none, name := "C", bases, methods := #[] }

/-- The model input of module `m` with the signatures `sigs`. -/
def input (m : String) (sigs : Array Specs.Signature) : PySpec.ModelInput :=
  { module := ModuleName.ofString! m, version := none, sigs }

def noneT : Specs.SpecType := .noneType .none
def intT : Specs.SpecType := .ident .none .builtinsInt

/-- The facts of the models `ms` whose task model is `demo_task`. -/
def facts (ms : List PySpec.ModelInput) : ModelFacts := modelFacts ["demo_task"] ms.toArray

#guard facts [input "demo_task" #[fn "report" noneT], input "_pyhard_aws" #[fn "call" intT]] ==
  { noClass := true, taskReturnsNone := true }
-- A task model function that returns another type than None, also a union with None.
#guard facts [input "demo_task" #[fn "report" noneT, fn "count" intT]] ==
  { noClass := true, taskReturnsNone := false }
#guard facts [input "demo_task" #[fn "report" (.union .none noneT intT)]] ==
  { noClass := true, taskReturnsNone := false }
-- A class in any model, whatever its bases and methods.
#guard facts [input "_pyhard_aws" #[cls #[]]] == { noClass := false, taskReturnsNone := true }
#guard facts [input "demo_task" #[cls #[.builtinsDict]]] == { noClass := false, taskReturnsNone := true }
#guard facts [input "_pyhard_aws" #[cls #[.typingTypedDict]]] ==
  { noClass := false, taskReturnsNone := true }

/-! ## The premises -/

/-- A manifest whose trusted entries are `trusted` and whose premises map `premises`. -/
def manifest (trusted : List TrustedEntry) (premises : List (String × String)) : Manifest :=
  { name := "t/1", argv := [], files := [], taskModels := [], generatedModules := [],
    reservedModules := [], admission := [], rules := { properties := [], trusted, reads := [] },
    premises }

/-- The sentence of the role `role`. -/
def sentence (role : String) : String := ((roleSentences.find? (·.1 == role)).map (·.2)).getD ""

def mf : TrustedEntry := .text "frames" (sentence "model-frames")
def av : TrustedEntry := .text "values" (sentence "answer-values")

#guard mappedPremises (manifest [mf, av] [("model-frames", "frames"), ("answer-values", "values")]) ==
  [("model-frames", "frames"), ("answer-values", "values")]
-- A role mapped to an entry with another text, to an id that the manifest doesn't list, or to an
-- entry of a stage, isn't mapped; nor is a role that the manifest doesn't map.
#guard mappedPremises (manifest [mf, .text "values" "CPython 3.12 runs the script."]
  [("model-frames", "frames"), ("answer-values", "values")]) == [("model-frames", "frames")]
#guard mappedPremises (manifest [av] [("model-frames", "frames"), ("answer-values", "values")]) ==
  [("answer-values", "values")]
#guard mappedPremises (manifest [.fromStage "frames" "admission", av]
  [("model-frames", "frames"), ("answer-values", "values")]) == [("answer-values", "values")]
#guard mappedPremises (manifest [mf, av] [("answer-values", "values")]) == [("answer-values", "values")]

end StrataPython.Dyn.VerifyRuleUTest
