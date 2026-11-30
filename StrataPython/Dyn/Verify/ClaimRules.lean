/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataDyn.Verify.Claims
public import StrataPython.Admission
public import Lean.Data.Json

set_option autoImplicit false

/-!
# Reading the claim rules of a runtime's manifest

`parseClaimRules` reads three fields of a runtime's manifest.json:
- `claims`: `{"properties": [...]}`, where each property has its `tag`, its report `id` and its
  `shape`: `{"tag", "id", "shape": "escape"}`, `{"tag", "id", "shape": "deny", "trustedEntry"}` with an
  optional `"checkName"`, or `{"tag", "id", "shape": "requires", "trustedEntry", "forms"}`, where
  `forms` is the text of a Python module that holds the clause forms;
- `trusted`: the runtime's trusted entries, each `{"id", "text"}` with an optional `"derivedFrom"`:
  the ids of other trusted entries of the manifest that the runtime derives this one from, none of
  them twice, none of them PyHard's own, and at least one; a report prints them with the entry, and
  nothing else reads them;
- `reads`: the runtime's read functions, each `{"function", "key"}`.

Every object must have exactly its fields, so that a misspelled field is refused, not ignored. A key
that occurs twice in one object can't reach these fields: Lean's JSON reader would keep the last one,
so `Manifest.parse` refuses such a manifest first, by the raw scan (`scanParse`). The rules are then
checked by `Profile.problem` (`StrataDyn/Verify/Claims.lean` in the StrataDyn package), with no module entries, and no trusted
id of the runtime may be one of PyHard's own (`pyhardTrustedIds`) or one of admission's trust kinds
(`Admission.modelTrustKinds`), which a report lists after the runtime's, so that a report names each
trusted id once. The rest of manifest.json is read elsewhere.

`mergeProfile` adds the module entries that the runtime's command reports for the modules it
generates (module, default property, display names) and checks the merged profile again.
-/

namespace StrataPython.Dyn.Verify

open Lean Strata.Dyn.Verify

public section

@[expose] section

/-- A function of the runtime that reads one member of an answer, with that member's key. -/
structure ReadFunction where
  function : String
  key : String
  deriving DecidableEq, Repr, Inhabited

/-- The claim rules of a runtime, its trusted entries, and its read functions. -/
structure ClaimRules where
  properties : List Property
  trusted : List TrustedEntry
  /-- For some trusted entries, by id, the other trusted entries that the runtime derives each one
  from. It isn't part of the profile: only a report reads it (`Context.derivedFrom`), to print it. -/
  derivedFrom : List (String × List String) := []
  reads : List ReadFunction
  deriving DecidableEq, Repr, Inhabited

/-- The profile of claim rules `c` with the module entries `entries`. -/
def ClaimRules.profile (c : ClaimRules) (entries : List ModuleEntry) : Profile :=
  { properties := c.properties, modules := entries, trusted := c.trusted }

/-- PyHard's own trusted entries, which every proved run lists, in the order that a report lists
them: what PyHard trusts about the runtime's trees and models. A runtime can't use the ids of these
entries (`pyhardTrustedIds`). -/
def pyhardTrusted : List TrustedEntry := [
  .text "runtime-trees" ("The runtime's command writes two Ion files for the script. One holds the admitted tree, " ++
    "which admission checks. The admitted tree is the parse of exactly the script's bytes by " ++
    "the CPython 3.12 version that runs the script, with every node, field, constant and " ++
    "range, changed only by the runtime's call rewrite. The call rewrite replaces code of the " ++
    "script with calls of the generated modules' functions, and adds imports of these " ++
    "functions. The other file holds the verified tree, which the translator reads. The " ++
    "verified tree is the admitted tree after the runtime's read rewrite, which replaces some " ++
    "reads of the admitted tree with calls of the generated modules' functions. When each " ++
    "import of a generated module only binds the names that it imports, and each call of one " ++
    "of the module's functions runs the code that the call stands for (see \"runtime-models\"), " ++
    "the admitted tree and the verified tree each run as the script's bytes run."),
  .text "runtime-models" ("Every model that the run loads, from the runtime's task models and from the modules that " ++
    "the runtime's command generates, is right about the code that the model stands for when " ++
    "the script runs. A task model stands for the module of the same name that the script " ++
    "imports, and each function of the model stands for that module's function of the same " ++
    "name. A generated module stands only for code that the call rewrite and the read rewrite " ++
    "replaced. Each call of one of the generated module's functions in the two trees stands " ++
    "for the code that these rewrites replaced with that call, apart from the evaluation of " ++
    "the call's own arguments. That code is code of the script or a read of the admitted " ++
    "tree. In this list of trusted entries, a model's library is the code that the model " ++
    "stands for, an import of a generated module only binds the names that it imports, and a " ++
    "call of a model function is a run of the code that the call stands for. Being right " ++
    "means two things. First, each import of a task model's module raises nothing, and it " ++
    "changes nothing that the script's code can name or read, other than the names that the " ++
    "import binds. Second, take a call of a model function whose arguments bind to the " ++
    "function's parameters, have their declared types, and meet the function's asserts and " ++
    "@requires decorators. If the code of such a call returns, the returned value has the " ++
    "function's declared return type and meets the function's @admit decorators. If that code " ++
    "raises, the exception meets the function's @admit_raise decorators. Each declared type, " ++
    "assert and decorator here means what PySpec reads it to mean.")]

/-- The ids of PyHard's own trusted entries. -/
def pyhardTrustedIds : List String := pyhardTrusted.map (·.id)

/-- Refuses `j` unless it is an object with every field of `required`, and no field outside
`required` and `optional`. -/
def fieldsExactly (what : String) (j : Json) (required : List String) (optional : List String := []) :
    Except String Unit := do
  let ks ← match j.getObj? with
    | .ok kvs => pure kvs.keys
    | .error _ => throw s!"{what} is not an object"
  for k in ks do
    unless required.contains k || optional.contains k do throw s!"{what} has an unknown field '{k}'"
  for k in required do
    unless ks.contains k do throw s!"{what} has no field '{k}'"

/-- Field `k` of object `j`, read by `get`. -/
def field {α : Type} (what : String) (j : Json) (k : String) (get : Json → Except String α)
    (type : String) : Except String α :=
  match j.getObjVal? k with
  | .error _ => .error s!"{what} has no field '{k}'"
  | .ok v => match get v with
    | .ok a => .ok a
    | .error _ => .error s!"the field '{k}' of {what} is not {type}"

/-- The property that `j` holds. -/
def parseProperty (j : Json) : Except String Property := do
  let what := match j.getObjValAs? String "tag" with
    | .ok t => s!"the property '{t}'"
    | .error _ => "a property"
  let shape ← field what j "shape" Json.getStr? "a string"
  let shape ← match shape with
    | "escape" =>
      fieldsExactly what j ["tag", "id", "shape"]
      pure Shape.escape
    | "deny" =>
      fieldsExactly what j ["tag", "id", "shape", "trustedEntry"] ["checkName"]
      let e ← field what j "trustedEntry" Json.getStr? "a string"
      let checkName ← match j.getObjVal? "checkName" with
        | .error _ => pure none
        | .ok _ => some <$> field what j "checkName" Json.getStr? "a string"
      pure (Shape.deny e checkName)
    | "requires" =>
      fieldsExactly what j ["tag", "id", "shape", "trustedEntry", "forms"]
      let e ← field what j "trustedEntry" Json.getStr? "a string"
      let forms ← field what j "forms" Json.getStr? "a string"
      pure (Shape.requires e forms)
    | s => throw s!"{what} has the shape '{s}', which is none of escape, deny and requires"
  let tag ← field what j "tag" Json.getStr? "a string"
  let id ← field what j "id" Json.getStr? "a string"
  return { tag, id, shape }

/-- The strings of the JSON array `j`, if `j` is one. -/
def stringArray? (j : Json) : Except String (List String) := do
  (← j.getArr?).toList.mapM Json.getStr?

/-- The trusted entry that `j` holds, and the ids that its `derivedFrom` names, if it has one. -/
def parseTrusted (j : Json) : Except String (TrustedEntry × Option (List String)) := do
  let what := "a trusted entry"
  fieldsExactly what j ["id", "text"] ["derivedFrom"]
  let id ← field what j "id" Json.getStr? "a string"
  let text ← field s!"the trusted entry '{id}'" j "text" Json.getStr? "a string"
  let derived ← match j.getObjVal? "derivedFrom" with
    | .error _ => pure none
    | .ok _ => some <$> field s!"the trusted entry '{id}'" j "derivedFrom" stringArray? "an array of strings"
  return (.text id text, derived)

/-- Why the `derivedFrom` of the trusted entry `id`, which names `ds`, can't be used, if it can't:
it names no entry, an entry twice, the entry itself, one of PyHard's own entries, or an id that
isn't one of `ids`, the manifest's trusted entries. -/
def derivedProblem (ids : List String) (id : String) (ds : List String) : Option String :=
  if ds.isEmpty then some s!"the trusted entry '{id}' is derived from no entry"
  else if let some d := firstRepeated ds then
    some s!"the trusted entry '{id}' names '{d}' twice in its derivedFrom"
  else ds.findSome? fun d =>
    if d == id then some s!"the trusted entry '{id}' is derived from itself"
    else if pyhardTrustedIds.contains d then
      some s!"the trusted entry '{id}' is derived from '{d}', one of PyHard's own trusted entries"
    else if !ids.contains d then
      some s!"the trusted entry '{id}' is derived from '{d}', which the manifest doesn't list"
    else none

/-- The read function that `j` holds. -/
def parseRead (j : Json) : Except String ReadFunction := do
  let what := "a read function"
  fieldsExactly what j ["function", "key"]
  let function ← field what j "function" Json.getStr? "a string"
  let key ← field s!"the read function '{function}'" j "key" Json.getStr? "a string"
  return { function, key }

/-- The claim rules of the manifest `m`, refused if they can't be read or can't be used. -/
def parseClaimRules (m : Json) : Except String ClaimRules := do
  let what := "the manifest"
  let claims ← field what m "claims" pure "an object"
  fieldsExactly "the claims of the manifest" claims ["properties"]
  let properties ← field "the claims of the manifest" claims "properties" Json.getArr? "an array"
  let properties ← properties.toList.mapM parseProperty
  let entries ← (← field what m "trusted" Json.getArr? "an array").toList.mapM parseTrusted
  let trusted := entries.map (·.1)
  let derivedFrom := entries.filterMap fun (e, d) => d.map (e.id, ·)
  let reads ← (← field what m "reads" Json.getArr? "an array").toList.mapM parseRead
  let rules : ClaimRules := { properties, trusted, derivedFrom, reads }
  if let some why := (rules.profile []).problem then throw why
  if let some e := trusted.find? (fun e => pyhardTrustedIds.contains e.id) then
    throw s!"the manifest's trusted entry '{e.id}' has the id of one of PyHard's own trusted entries"
  if let some e := trusted.find? (fun e => Admission.modelTrustKinds.any (·.1 == e.id)) then
    throw s!"the manifest's trusted entry '{e.id}' has the id of one of admission's trust kinds"
  if let some why := derivedFrom.findSome? fun (id, ds) => derivedProblem (trusted.map (·.id)) id ds then
    throw why
  if let some f := firstRepeated (reads.map (·.function)) then
    throw s!"the manifest names the read function '{f}' twice"
  return rules

/-- The profile of claim rules `c` with the module entries `entries` that the runtime's command
reports, refused if it can't be used. -/
def mergeProfile (c : ClaimRules) (entries : List ModuleEntry) : Except String Profile :=
  let p := c.profile entries
  match p.problem with
  | some why => .error why
  | none => .ok p

end

end -- public section

end StrataPython.Dyn.Verify
