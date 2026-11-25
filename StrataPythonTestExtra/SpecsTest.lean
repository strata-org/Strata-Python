/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import all StrataPython.Specs
meta import all StrataPython.Specs.DDM
meta import StrataPython.Specs.ToLaurel
meta import StrataLaurel.Implementation.Grammar.AbstractToConcreteTreeTranslator
meta import StrataPython.PythonDialect
meta import StrataPythonTest.Util.Python

open StrataDDM (SourceRange)
open StrataPython
open StrataPython.Specs

meta section
def testDir : System.FilePath := "StrataPythonTestExtra/Specs"

def expectedPySpec :=
#strata
program PythonSpecs;
extern "BaseClass" from "basetypes.BaseClass";
function "dict_function" {
  args: [
    x : ident("typing.Dict", ident("builtins.int"), ident("typing.Any")) [default: ]
  ]
  kwonly: [
  ]
  return: ident("typing.Any")
  overload: false
  preconditions: [
  ]
  postconditions: [
  ]
}
function "list_function" {
  args: [
    x : ident("typing.List", ident("builtins.int")) [default: ]
  ]
  kwonly: [
  ]
  return: ident("typing.Any")
  overload: false
  preconditions: [
  ]
  postconditions: [
  ]
}
function "sequence_function" {
  args: [
    x : ident("typing.Sequence", ident("builtins.int")) [default: ]
  ]
  kwonly: [
  ]
  return: ident("typing.Any")
  overload: false
  preconditions: [
  ]
  postconditions: [
  ]
}
function "base_function"{
  args: [
    x : ident("basetypes.BaseClass") [default: ]
  ]
  kwonly: [
  ]
  return: ident("typing.Any")
  overload: false
  preconditions: [
  ]
  postconditions: [
  ]
}
class "MainClass" {
  bases: []
  fields: []
  classVars: []
  subclasses: []
  exhaustive: false
  function "main_method"{
    args: [
      self : ident("main.MainClass") [default: ]
      x : ident("basetypes.BaseClass") [default: ]
    ]
    kwonly: [
    ]
    return: ident("typing.Any")
    overload: false
    preconditions: [
    ]
    postconditions: [
    ]
  }
}
function "main_function"{
  args: [
    x : ident("main.MainClass") [default: ]
  ]
  kwonly: [
  ]
  return: ident("typing.Any")
  overload: false
  preconditions: [
  ]
  postconditions: [
  ]
}
function "kwargs_function"{
  args: [
  ]
  kwonly: [
  ]
  kwargs: kw : ident("builtins.int")
  return: ident("typing.Any")
  overload: false
  preconditions: [
    ensure(isinstance(kw[name], "str"), "Expected name to be str")
    ensure(kw[count] >=_int 1, "Expected count >= 1")
  ]
  postconditions: [
  ]
}
type "TestRequest" = dict(
  Name : ident("builtins.str") [required=true]
  Items : ident("typing.List", ident("builtins.str")) [required=false]
  Tags : ident("typing.Mapping", ident("builtins.str"), ident("builtins.str")) [required=false]
)
function "fstring_and_regex"{
  args: [
  ]
  kwonly: [
  ]
  kwargs: params : Unpack[dict(
    Name : ident("builtins.str") [required=true]
    Items : ident("typing.List", ident("builtins.str")) [required=false]
    Tags : ident("typing.Mapping", ident("builtins.str"), ident("builtins.str")) [required=false]
  )]
  return: ident("_types.NoneType")
  overload: false
  preconditions: [
    ensure(stringLen(params[Name]) >=_int 1, "Expected len(params[\"Name\"]) >= 1, got "{stringLen(params[Name]) from "len(params[\"Name\"])"})
    ensure(stringLen(params[Name]) <=_int 100, "Expected len(params[\"Name\"]) <= 100, got "{stringLen(params[Name]) from "len(params[\"Name\"])"})
    ensure(regex(params[Name], "^[a-zA-Z]+$"), "params[\"Name\"] did not match pattern")
    ensure(Items in params => forall(params[Items], item, stringLen(item) >=_int 1), "Expected len(item) >= 1, got "{stringLen(item) from "len(item)"})
    ensure(Items in params => forall(params[Items], item, stringLen(item) <=_int 50), "Expected len(item) <= 50, got "{stringLen(item) from "len(item)"})
    ensure(Tags in params => forallDict(params[Tags], tag_key, tag_val, stringLen(tag_key) >=_int 1), "Expected len(tag_key) >= 1, got "{stringLen(tag_key) from "len(tag_key)"})
  ]
  postconditions: [
  ]
}
type "FloatRequest" = dict(
  SampleSize : ident("builtins.float") [required=false]
  Score : ident("builtins.float") [required=false]
  Count : ident("builtins.int") [required=false]
)
function "float_and_negative_bounds"{
  args: [
  ]
  kwonly: [
  ]
  kwargs: fp : Unpack[dict(
    SampleSize : ident("builtins.float") [required=false]
    Score : ident("builtins.float") [required=false]
    Count : ident("builtins.int") [required=false]
  )]
  return: ident("_types.NoneType")
  overload: false
  preconditions: [
    ensure(Score in fp => fp[Score] >=_float "0.0", "Expected Score >= 0.0")
    ensure(Score in fp => fp[Score] <=_float "1.0", "Expected Score <= 1.0")
    ensure(not(Score in fp) => fp[SampleSize] >=_float "0", "Expected SampleSize >= 0 when no Score")
    ensure(SampleSize in fp => fp[SampleSize] >=_float "0", "Expected SampleSize >= 0")
    ensure(Score in fp => fp[Score] >=_float "-0.5", "Expected Score >= -0.5")
    ensure(Count in fp => fp[Count] >=_int -1, "Expected Count >= -1")
  ]
  postconditions: [
  ]
}
class "InnerHelper" {
  bases: []
  fields: []
  classVars: []
  subclasses: []
  exhaustive: false
}
class "ClassWithInit" {
  bases: []
  fields: [
    helper : ident("main._InnerHelper") "_InnerHelper()"
  ]
  classVars: []
  subclasses: [
    class "_InnerHelper" {
      bases: ["main.InnerHelper"]
      fields: []
      classVars: []
      subclasses: []
      exhaustive: false
      function "do_work"{
        args: [
          self : ident("main._InnerHelper") [default: ]
        ]
        kwonly: [
        ]
        return: ident("_types.NoneType")
        overload: false
        preconditions: [
        ]
        postconditions: [
        ]
      }
    }
  ]
  exhaustive: false
  function "__init__"{
    args: [
      self : ident("main.ClassWithInit") [default: ]
    ]
    kwonly: [
    ]
    return: ident("typing.Any")
    overload: false
    preconditions: [
    ]
    postconditions: [
    ]
  }
}
#end

meta def testCase : IO Unit := withPython fun pythonCmd => do
  IO.FS.withTempFile fun _handle dialectFile => do
    IO.FS.writeBinFile dialectFile StrataPython.Python.toIon
    IO.FS.withTempDir fun strataDir => do
      let r ←
        translateFile
          (pythonCmd := toString pythonCmd)
          (dialectFile := dialectFile)
          (strataDir := strataDir)
          (pythonFile := testDir / "main.py")
          (searchPath := testDir)
          (.ofComponent (.ofString "main"))
          |>.toBaseIO
      match r with
      | .ok (sigs, warnings) =>
        let pgm := toDDMProgram sigs
        let pgmCommands := pgm.commands.map (·.mapAnn (fun _ => ()))
        let expCommands := expectedPySpec.commands.map (·.mapAnn (fun _ => ()))
        if pgmCommands != expCommands then
          -- Find first differing command index
          let mut diffMsg := s!"actual has {pgmCommands.size} commands, expected {expCommands.size}"
          for i in [:pgmCommands.size.max expCommands.size] do
            let actual := pgmCommands[i]?
            let expected := expCommands[i]?
            if actual != expected then
              diffMsg := s!"Command {i} differs."
              break
          throw <| IO.userError s!"PySpec output mismatch. {diffMsg}"
        -- from re import compile resolves via prelude without warnings
        if !warnings.isEmpty then
          let warnStr := warnings.foldl (init := "") fun acc w => s!"{acc}\n  {w}"
          throw <| IO.userError s!"Unexpected warnings:{warnStr}"
      | .error e =>
        throw <| IO.userError e

#guard_msgs in
#eval testCase

/-- Translate a `native_cases/<stem>.py` fixture, returning its signatures and
    warnings. `check` receives them on success; a translation error is rethrown. -/
meta def runNativeCase (stem : String)
    (check : Array Signature → Array String → IO Unit)
    (dir : System.FilePath := testDir / "native_cases") (searchPath : System.FilePath := testDir)
    (modulePrefix : String := "native_cases.") : IO Unit :=
  withPython fun pythonCmd => do
    IO.FS.withTempFile fun _handle dialectFile => do
      IO.FS.writeBinFile dialectFile StrataPython.Python.toIon
      IO.FS.withTempDir fun strataDir => do
        let r ←
          translateFile
            (pythonCmd := toString pythonCmd)
            (dialectFile := dialectFile)
            (strataDir := strataDir)
            (pythonFile := dir / (stem ++ ".py"))
            (searchPath := searchPath)
            (StrataPython.ModuleName.ofString! (modulePrefix ++ stem))
            |>.toBaseIO
        match r with
        | .ok (sigs, warnings) => check sigs warnings
        | .error e => throw <| IO.userError e

/-- Like `runNativeCase` but expects a translation error, and returns its message; `none` when
    `withPython` skips the Python tests. -/
meta def nativeCaseError (stem : String) (dir : System.FilePath := testDir / "native_cases")
    (searchPath : System.FilePath := testDir) (modulePrefix : String := "native_cases.") :
    IO (Option String) := do
  let msg ← IO.mkRef none
  withPython fun pythonCmd => do
    IO.FS.withTempFile fun _handle dialectFile => do
      IO.FS.writeBinFile dialectFile StrataPython.Python.toIon
      IO.FS.withTempDir fun strataDir => do
        let r ←
          translateFile
            (pythonCmd := toString pythonCmd)
            (dialectFile := dialectFile)
            (strataDir := strataDir)
            (pythonFile := dir / (stem ++ ".py"))
            (searchPath := searchPath)
            (StrataPython.ModuleName.ofString! (modulePrefix ++ stem))
            |>.toBaseIO
        match r with
        | .ok _ => throw <| IO.userError s!"{stem}: expected a hard error, but translation succeeded"
        | .error e => msg.set (some e)
  msg.get

/-- Expect a translation error whose message contains `needle` (empty `needle` accepts any
    error). -/
meta def expectNativeCaseError (stem : String) (needle : String) : IO Unit := do
  let some e ← nativeCaseError stem | return
  unless e.contains needle do
    throw <| IO.userError s!"{stem}: expected error containing \"{needle}\", got: {e}"

/-- Expect one error line for each `(line, message)`: on that line of the fixture, with a
message that starts with `message`. -/
meta def expectNativeCaseErrorsAt (stem : String) (expected : Array (Nat × String))
    (dir : System.FilePath := testDir / "native_cases") (searchPath : System.FilePath := testDir)
    (modulePrefix : String := "native_cases.") : IO Unit := do
  let some e ← nativeCaseError stem dir searchPath modulePrefix | return
  let lines := e.splitOn "\n"
  for (line, msg) in expected do
    let found := lines.any fun l =>
      match (l.splitOn s!"{stem}.py:{line}:").drop 1 with
      | rest :: _ => ((rest.splitOn ": ").drop 1 |> ": ".intercalate).startsWith msg
      | [] => false
    unless found do
      throw <| IO.userError s!"{stem}: expected an error on line {line} starting with \"{msg}\", got: {e}"

meta def findFn (sigs : Array Signature) (name : String) : IO Specs.FunctionDecl := do
  let some d := sigs.findSome?
      (fun | .functionDecl d => if d.name == name then some d else none | _ => none)
    | throw <| IO.userError s!"function `{name}` not found"
  return d

meta def findClass (sigs : Array Signature) (name : String) : IO Specs.ClassDef := do
  let some d := sigs.findSome?
      (fun | .classDef d => if d.name == name then some d else none | _ => none)
    | throw <| IO.userError s!"class `{name}` not found"
  return d

meta def findMethod (c : Specs.ClassDef) (name : String) : IO Specs.FunctionDecl := do
  let some d := c.methods.findSome? (fun d => if d.name == name then some d else none)
    | throw <| IO.userError s!"method `{name}` not found"
  return d

meta def expect (cond : Bool) (msg : String) : IO Unit :=
  unless cond do throw <| IO.userError msg

-- A function without a return annotation gets the return type `typing.Any`.
#guard_msgs in
#eval runNativeCase "missing_return" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.returnType.asIdent == some .typingAny) "expected the return type typing.Any"

-- Native `@requires(lambda …: pred)` populates `FunctionDecl.preconditions`, with the
-- predicate content preserved (`x >= 0`, not a placeholder).
#guard_msgs in
#eval runNativeCase "requires_basic" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.preconditions.size == 1) s!"expected 1 precondition, got {f.preconditions.size}"
  expect (f.preconditions[0]!.formula.softBEq (.intGe (.var "x" .none) (.intLit 0 .none) .none))
    "precondition formula did not match `x >= 0`"

-- Native `@ensures(lambda result: pred)` populates `FunctionDecl.postconditions`.
#guard_msgs in
#eval runNativeCase "ensures_basic" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.postconditions.size == 1) s!"expected 1 postcondition, got {f.postconditions.size}"
  expect (f.postconditions[0]!.softBEq (.intGe (.var "result" .none) (.intLit 0 .none) .none))
    "postcondition formula did not match `result >= 0`"

-- Native `@admit(lambda result: pred)` populates
-- `FunctionDecl.admittedPostconditions`, not `postconditions`.
#guard_msgs in
#eval runNativeCase "admit_basic" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.admittedPostconditions.size == 1)
    s!"expected 1 admitted postcondition, got {f.admittedPostconditions.size}"
  expect (f.admittedPostconditions[0]!.softBEq
      (.intGe (.var "result" .none) (.intLit 0 .none) .none))
    "admitted postcondition formula did not match `result >= 0`"
  expect f.postconditions.isEmpty
    "@admit must not populate the verified `postconditions` store"

-- `@admit_raise` populates its own store, with `exc` bound to the raised exception, in source
-- order, and reads parameters as `@admit` does.
#guard_msgs in
#eval runNativeCase "admit_raise_basic" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect (f.raisedPostconditions.size == 2)
    s!"expected 2 raised postconditions, got {f.raisedPostconditions.size}"
  expect (f.raisedPostconditions[0]!.softBEq
      (.isInstanceOf (.var "exc" .none) "Exception" .none))
    s!"first raised postcondition is not isinstance(exc, Exception): {f.raisedPostconditions[0]!}"
  expect (f.raisedPostconditions[1]!.softBEq (.intGe (.var "n" .none) (.intLit 0 .none) .none))
    s!"second raised postcondition is not n >= 0: {f.raisedPostconditions[1]!}"
  expect f.admittedPostconditions.isEmpty "@admit_raise must not populate the @admit store"
  let g ← findFn sigs "g"
  expect (g.raisedPostconditions.size == 1 && g.raisedPostconditions[0]!.softBEq (.boolLit false .none))
    s!"never raises: {g.raisedPostconditions}"
  -- A misnamed binder is unbound at the use site, as for `@admit`.
  expect (warnings.any (·.contains "@admit_raise: lambda parameter 'e' is unbound at the use site"))
    s!"expected the unbound binder warning, got {warnings}"

-- An `@admit_raise` that PySpec can't read faithfully is left out with a warning, as an `@admit`
-- is: a missing free postcondition only weakens the model.
#guard_msgs in
#eval runNativeCase "admit_raise_unfaithful" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect f.raisedPostconditions.isEmpty s!"the unfaithful clause was stored: {f.raisedPostconditions}"
  expect (warnings.any (·.contains "@admit_raise dropped: PySpec can't read it faithfully"))
    s!"expected the dropped-clause warning, got {warnings}"
  expect (f.dropped.any (·.kind == .admitRaise)) "the unfaithful clause was not recorded as dropped"

-- `@ensures` and `@admit` on one function populate their own stores with no
-- cross-wiring.
#guard_msgs in
#eval runNativeCase "admit_with_ensures" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.postconditions.size == 1)
    s!"expected 1 postcondition, got {f.postconditions.size}"
  expect (f.postconditions[0]!.softBEq (.intGe (.var "result" .none) (.intLit 0 .none) .none))
    "postcondition formula did not match `result >= 0`"
  expect (f.admittedPostconditions.size == 1)
    s!"expected 1 admitted postcondition, got {f.admittedPostconditions.size}"
  expect (f.admittedPostconditions[0]!.softBEq
      (.intLe (.var "result" .none) (.intLit 100 .none) .none))
    "admitted postcondition formula did not match `result <= 100`"

-- A dynamic-key dict comparison is admitted through the numeric fallback
-- rather than dropped (`isFieldRead` covers `getItem`).
#guard_msgs in
#eval runNativeCase "admit_dict_dynamic_ge" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect warnings.isEmpty s!"unexpected warnings: {warnings}"
  expect (f.admittedPostconditions.size == 1)
    s!"expected 1 admitted postcondition, got {f.admittedPostconditions.size}"
  expect (f.admittedPostconditions[0]!.softBEq
      (.pcmp .ge
        (.getItem (.var "d1" .none) (.var "k1" .none) .none)
        (.getItem (.var "d2" .none) (.var "k2" .none) .none)
        .none))
    "admitted postcondition did not match `d1[k1] >= d2[k2]`"

-- A constant-key subscript on a non-str-keyed dict is dropped with the same
-- message as the dynamic-key branch, not mistranslated as a string lookup.
#guard_msgs in
#eval runNativeCase "admit_int_dict_const_subscript" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect f.admittedPostconditions.isEmpty
    s!"expected the int-keyed subscript contract to be dropped, got {f.admittedPostconditions.size}"
  expect (warnings.any (·.contains "subscript subject is not a string-keyed Dict/Mapping/TypedDict"))
    s!"expected the non-string-keyed dict warning, got: {warnings}"

-- Native `@modifies(lambda …: target)` populates `FunctionDecl.modifies`.
#guard_msgs in
#eval runNativeCase "modifies_basic" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.modifies.size == 1) s!"expected 1 modifies target, got {f.modifies.size}"
  expect (f.modifies[0]!.softBEq (.var "x" .none)) "modifies target did not match `x`"

-- Native `@ghost(name="g")` populates `FunctionDecl.ghosts`; name-only carries no
-- type/init.
#guard_msgs in
#eval runNativeCase "ghost_basic" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.ghosts.size == 1) s!"expected 1 ghost, got {f.ghosts.size}"
  expect (f.ghosts[0]!.name == "g") s!"expected ghost name `g`, got {f.ghosts[0]!.name}"
  expect (f.ghosts[0]!.type.isNone && f.ghosts[0]!.init.isNone) "ghost `g` should have no type= or init="

-- Native `@ghost(name="g", type=int, init=0)` captures the declared type and initializer.
#guard_msgs in
#eval runNativeCase "ghost_typed" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.ghosts.size == 1) s!"expected 1 ghost, got {f.ghosts.size}"
  expect (f.ghosts[0]!.name == "g") s!"expected ghost name `g`, got {f.ghosts[0]!.name}"
  expect f.ghosts[0]!.type.isSome "expected ghost `g` to carry a declared type= (int)"
  let some ginit := f.ghosts[0]!.init
    | throw <| IO.userError "expected ghost `g` to carry an init= expression"
  expect (ginit.softBEq (.intLit 0 .none)) "ghost init= did not match `0`"

-- Native `@invariant(lambda self: pred)` populates `ClassDef.invariants` with the real
-- translated predicate (`self.x >= 0` ⇒ getIndex), not a placeholder.
#guard_msgs in
#eval runNativeCase "invariant_basic" fun sigs _ => do
  let c ← findClass sigs "C"
  expect (c.invariants.size == 1) s!"expected 1 invariant, got {c.invariants.size}"
  let expected : SpecExpr :=
    .intGe (.getIndex (.var "self" .none) "x" .none) (.intLit 0 .none) .none
  expect ((c.invariants[0]!.formula.map (·.softBEq expected)).getD false)
    "invariant was not translated to `self.x >= 0` (placeholder or mismatch)"

-- Field-to-field ordering uses generic comparisons in every role that permits
-- field access, including class invariants.
#guard_msgs in
#eval runNativeCase "invariant_field_order" fun sigs warnings => do
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  let ge ← findClass sigs "CGe"
  let le ← findClass sigs "CLe"
  expect (ge.invariants.size == 1) s!"expected 1 >= invariant, got {ge.invariants.size}"
  expect (le.invariants.size == 1) s!"expected 1 <= invariant, got {le.invariants.size}"
  expect ((ge.invariants[0]!.formula.map (·.softBEq
            (.pcmp .ge
              (.getIndex (.var "self" .none) "a" .none)
              (.getIndex (.var "self" .none) "b" .none)
              .none))).getD false)
    "field-to-field >= invariant was not preserved"
  expect ((le.invariants[0]!.formula.map (·.softBEq
            (.pcmp .le
              (.getIndex (.var "self" .none) "a" .none)
              (.getIndex (.var "self" .none) "b" .none)
              .none))).getD false)
    "field-to-field <= invariant was not preserved"

-- Multiple `@requires` on one function accumulate (order-independent).
#guard_msgs in
#eval runNativeCase "requires_multiple" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.preconditions.size == 2) s!"expected 2 preconditions, got {f.preconditions.size}"
  expect (f.preconditions.any (·.formula.softBEq (.intGe (.var "x" .none) (.intLit 0 .none) .none)))
    "missing precondition `x >= 0`"
  expect (f.preconditions.any (·.formula.softBEq (.intLe (.var "x" .none) (.intLit 100 .none) .none)))
    "missing precondition `x <= 100`"

-- An extra positional argument after the lambda is warned about, but the predicate is still
-- recognized.
#guard_msgs in
#eval runNativeCase "requires_extra_positional" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect (f.preconditions.size == 1)
    s!"expected the predicate to still be recognized (1 precondition), got {f.preconditions.size}"
  expect (warnings.any (·.contains "extra positional")) "expected a warning about extra positional arguments"

-- A contract binder matching the function's `**kwargs` parameter is NOT flagged as unbound
-- (`functionParamNames` includes it), and `kw["a"]` translates.
#guard_msgs in
#eval runNativeCase "requires_kwargs" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect (f.preconditions.size == 1) s!"expected 1 precondition, got {f.preconditions.size}"
  expect (!warnings.any (·.contains "unbound at the use site"))
    "the **kwargs binder was wrongly flagged as unbound"

-- `@modifies(lambda self: self.x)` on a method may reference `self.x` (field access is on
-- for the not-yet-lowered targets) — the mirror of the `@requires` case below, which may
-- not.
#guard_msgs in
#eval runNativeCase "modifies_self" fun sigs _ => do
  let m ← findMethod (← findClass sigs "C") "m"
  expect (m.modifies.size == 1) s!"expected 1 modifies target, got {m.modifies.size}"
  expect (m.modifies[0]!.softBEq (.getIndex (.var "self" .none) "x" .none))
    "modifies target did not match `self.x` (getIndex self x)"

-- `self.x` inside `@requires` (a lowered kind) is unsupported: the predicate is dropped
-- with a warning, not stored or hard-errored.
#guard_msgs in
#eval runNativeCase "requires_self_method" fun sigs warnings => do
  let m ← findMethod (← findClass sigs "C") "m"
  expect (m.preconditions.size == 0)
    s!"expected `self.x` @requires to be dropped (0 preconditions), got {m.preconditions.size}"
  expect (warnings.any (·.contains "unsupported expression"))
    "expected an unsupported-expression warning for `self.x` in @requires"

-- A buried placeholder (`len("foo") >= 1` ⇒ `intGe(stringLen(placeholder), 1)`) is dropped
-- by the deep `containsPlaceholder` check, with a diagnostic. A shallow top-level check
-- would wrongly store it.
#guard_msgs in
#eval runNativeCase "requires_buried_placeholder" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect (f.preconditions.size == 0)
    s!"expected the buried-placeholder predicate to be dropped (0 preconditions), got {f.preconditions.size}"
  expect (warnings.any (·.contains "unsupported expression in contract"))
    "expected a diagnostic for the dropped buried-placeholder predicate"

-- A malformed `@requires` (argument is not a lambda) is a hard error.
#guard_msgs in
#eval expectNativeCaseError "requires_malformed" "expects a lambda"

-- A qualified `@icontract.requires` is declined by the native scheme and rejected
-- downstream: it falls through to `pySpecValue`, which fails to resolve the
-- qualified name `icontract.requires` (an unknown identifier), so the decorator
-- is neither absorbed as a precondition nor accepted.
#guard_msgs in
#eval expectNativeCaseError "icontract_decline" "Unknown identifier icontract.requires"

-- `len` of a `str` is `stringLen`; `len` of a list or of an `Any` is the generic `len`.
#guard_msgs in
#eval runNativeCase "len_by_type" fun sigs warnings => do
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  let f ← findFn sigs "f"
  expect (f.preconditions.size == 3) s!"expected 3 preconditions, got {f.preconditions.size}"
  expect (f.preconditions[0]!.formula.softBEq
      (.intGe (.len (.var "xs" .none) .none) (.intLit 1 .none) .none))
    s!"`len(xs) >= 1` on a list: got {f.preconditions[0]!.formula}"
  expect (f.preconditions[1]!.formula.softBEq
      (.intGe (.stringLen (.var "s" .none) .none) (.intLit 1 .none) .none))
    s!"`len(s) >= 1` on a str: got {f.preconditions[1]!.formula}"
  expect (f.preconditions[2]!.formula.softBEq
      (.intLe (.len (.var "a" .none) .none) (.intLit 3 .none) .none))
    s!"`len(a) <= 3` on an Any: got {f.preconditions[2]!.formula}"

-- `"@" in email` on a `str` is `containsKey`, whose meaning is CPython's `in` for any
-- container.
#guard_msgs in
#eval runNativeCase "in_any_container" fun sigs warnings => do
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  let f ← findFn sigs "f"
  expect (f.preconditions.size == 1) s!"expected 1 precondition, got {f.preconditions.size}"
  expect (f.preconditions[0]!.formula.softBEq (.containsKey (.var "email" .none) "@" .none))
    s!"`\"@\" in email`: got {f.preconditions[0]!.formula}"

-- Signatures that PySpec does not support are errors that reject the model.

#guard_msgs in
#eval expectNativeCaseError "varargs_param" "f: *args is not supported"

#guard_msgs in
#eval expectNativeCaseError "method_type_params" "get: type parameters are not supported"

-- `Optional[T]` reads as `Union[T, None]`, also as `typing.Optional[T]`, and `typing.X[...]`
-- reads as `X[...]`.
#guard_msgs in
#eval runNativeCase "optional_types" fun sigs warnings => do
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  let f ← findFn sigs "f"
  let tps := f.args.args.map (·.type)
  expect (tps.size == 4 && tps[0]! == tps[2]! && tps[1]! == tps[3]! && f.returnType == tps[0]!)
    s!"types: {tps.map toString}, returns {f.returnType}"
  expect (toString tps[0]! != toString tps[1]!) s!"types: {tps.map toString}"
  expect (toString tps[0]! == "Union[_types.NoneType, builtins.str]") s!"Optional[str]: {tps[0]!}"
  let g ← findFn sigs "g"
  expect ((g.args.args.map (toString ·.type)) == #["typing.List[builtins.str]", "typing.Dict[builtins.str, builtins.int]"])
    s!"g: {g.args.args.map (toString ·.type)}"

-- `Optional` with two arguments is an error, as in CPython.
#guard_msgs in
#eval expectNativeCaseError "optional_two_args" "Optional expects one argument."

-- After `import typing as t`, `t.Optional[int]` reads as `Optional[int]`.
#guard_msgs in
#eval runNativeCase "typing_alias_prefix" fun sigs warnings => do
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  let f ← findFn sigs "f"
  let tps := f.args.args.map (·.type)
  expect (tps.size == 2 && tps[0]! == tps[1]!) s!"types: {tps.map toString}"

-- A model that binds a typing name a second time, in the module or in a class body, is
-- rejected: PySpec would read the name as the typing import, and CPython as the other binding.
#guard_msgs in
#eval expectNativeCaseError "rebind_typing_module" "'typing' has another binding than its typing import"
#guard_msgs in
#eval expectNativeCaseError "rebind_typing_class" "'typing' has another binding than its typing import"
#guard_msgs in
#eval expectNativeCaseError "rebind_typing_name" "'List' has another binding than its typing import"
#guard_msgs in
#eval expectNativeCaseError "rebind_typing_class_body" "'List' is bound in a class body"
#guard_msgs in
#eval expectNativeCaseError "rebind_typing_walrus" "'List' has another binding than its typing import"
#guard_msgs in
#eval expectNativeCaseError "rebind_typing_annassign" "'List' has another binding than its typing import"
#guard_msgs in
#eval expectNativeCaseError "rebind_typing_target" "'List' has another binding than its typing import"
#guard_msgs in
#eval expectNativeCaseError "rebind_typing_one_import" "'List' has another binding than its typing import"
#guard_msgs in
#eval expectNativeCaseError "rebind_typing_nested_class" "'Dict' is bound in a class body"
#guard_msgs in
#eval expectNativeCaseError "rebind_typing_alias_import" "'t' has another binding than its typing import"

-- A subscript through a module name that `import typing` didn't bind is an error.
#guard_msgs in
#eval expectNativeCaseError "prefix_other_module" "Could not interpret"

-- A pin of a result that is wrong today: after `m = 0`, PySpec still reads `m.ServiceClass`
-- through the import. The typing check covers typing names only.
#guard_msgs in
#eval runNativeCase "rebound_module_attr" fun sigs _ => do
  let f ← findFn sigs "f"
  expect ((f.args.args.map (toString ·.type)) == #["import_test.service.module.ServiceClass"])
    s!"f: {f.args.args.map (toString ·.type)}"

-- The same typing import twice, and a field without a value, are not other bindings.
#guard_msgs in
#eval runNativeCase "typing_import_kept" fun sigs warnings => do
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  let m ← findMethod (← findClass sigs "C") "m"
  expect ((m.args.args.map (toString ·.type)) == #["native_cases.typing_import_kept.C", "typing.List[builtins.int]"])
    s!"m: {m.args.args.map (toString ·.type)}"

-- A method named `dict` shadows the builtin in the rest of the class body, so the model is
-- rejected.
#guard_msgs in
#eval expectNativeCaseErrorsAt "method_named_dict" #[(7, "the class body of C reads 'dict'")]
-- PySpec reads `x != "A"` as `not (x == "A")`, and `"k" not in d` as `not ("k" in d)`, also
-- inside a quantifier and as the condition of an `if`.
#guard_msgs in
#eval runNativeCase "negated_string_patterns" fun sigs warnings => do
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  let f ← findFn sigs "f"
  expect (f.preconditions.size == 4) s!"expected 4 preconditions, got {f.preconditions.size}"
  let notLocal : SpecExpr := .not (.enumMember (.var "region" .none) #["local"] .none) .none
  expect (f.preconditions[0]!.formula.softBEq notLocal)
    s!"`region != \"local\"`: got {f.preconditions[0]!.formula}"
  expect (f.preconditions[1]!.formula.softBEq
      (.not (.containsKey (.var "tags" .none) "secret" .none) .none))
    s!"`\"secret\" not in tags`: got {f.preconditions[1]!.formula}"
  expect (f.preconditions[2]!.formula.softBEq
      (.quantifier .forall (.overList "t") (.var "names" .none)
        (.not (.enumMember (.var "t" .none) #[""] .none) .none) .none))
    s!"`all(t != \"\" for t in names)`: got {f.preconditions[2]!.formula}"
  expect (f.preconditions[3]!.formula.softBEq
      (.implies notLocal (.intGe (.var "n" .none) (.intLit 1 .none) .none) .none))
    s!"`if region != \"local\": assert n >= 1`: got {f.preconditions[3]!.formula}"
  -- ToLaurel reads each negated literal as Python's `!=`, which holds for a non-string value,
  -- and not as a comparison of the value's unchecked string content.
  let r := Specs.ToLaurel.signaturesToLaurel "negated_string_patterns.py" sigs
    (StrataPython.ModuleName.ofString! "native_cases.negated_string_patterns")
  let some proc := r.program.staticProcedures.find? (·.name.text.endsWith "_f")
    | throw <| IO.userError s!"no procedure f: {r.program.staticProcedures.map (·.name.text)}"
  let text := toString (Strata.Laurel.formatProcedure proc)
  expect ((text.splitOn "PNEq(").length - 1 == 3 && (text.splitOn "as_string!").length == 1)
    s!"lowered: {text}"

-- Any other comparison with a string literal is still dropped, with exactly one warning.
#guard_msgs in
#eval runNativeCase "string_literal_other" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect (f.preconditions.size == 0) s!"expected 0 preconditions, got {f.preconditions.size}"
  expect (warnings.size == 1 && warnings[0]!.contains "unsupported expression in assert; dropped")
    s!"expected only the dropped-assertion warning, got {warnings}"

-- `"k" not in c` and `"k" in c` with a container that doesn't translate: for each, one
-- warning for the call, one for the comparison, and the dropped-assertion warning.
#guard_msgs in
#eval runNativeCase "in_untranslatable_container" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect (f.preconditions.size == 0) s!"expected 0 preconditions, got {f.preconditions.size}"
  expect (warnings.size == 6) s!"expected 6 warnings, got {warnings}"
  for i in [0, 3] do
    expect (warnings[i]!.contains "unsupported call: g(...)") s!"warning {i}: {warnings[i]!}"
    expect (warnings[i+1]!.contains "unsupported comparison") s!"warning {i+1}: {warnings[i+1]!}"
    expect (warnings[i+2]!.contains "unsupported expression in assert; dropped")
      s!"warning {i+2}: {warnings[i+2]!}"

-- An `or` merges into one `enumMember` only when every branch is an `enumMember` on one
-- subject; otherwise every branch is kept.
#guard_msgs in
#eval runNativeCase "or_with_enum" fun sigs warnings => do
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  let f ← findFn sigs "f"
  let x : SpecExpr := .var "x" .none
  let expected : Array SpecExpr := #[
    .enumMember x #["a", "b"] .none,
    .or (.pcmp .eq x (.noneLit .none) .none) (.enumMember x #["ok"] .none) .none,
    .or (.not (.enumMember x #["A"] .none) .none) (.enumMember x #["B"] .none) .none,
    .or (.or (.enumMember x #["A"] .none) (.enumMember (.var "y" .none) #["B"] .none) .none)
      (.enumMember x #["C"] .none) .none ]
  expect (f.preconditions.size == expected.size)
    s!"expected {expected.size} preconditions, got {f.preconditions.size}"
  for i in [:expected.size] do
    expect (f.preconditions[i]!.formula.softBEq expected[i]!)
      s!"precondition {i}: got {f.preconditions[i]!.formula}"

-- A `u` prefix changes nothing: `Literal[u"a"]` is `Literal["a"]`.
#guard_msgs in
#eval runNativeCase "literal_u_prefix" fun sigs warnings => do
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  let f ← findFn sigs "f"
  expect (f.args.args[0]!.type.asStringLiteral == some "a")
    s!"expected Literal[\"a\"], got {f.args.args[0]!.type}"

-- Duplicate `@ghost(name="g")` on one declaration is a hard error.
#guard_msgs in
#eval expectNativeCaseError "ghost_dup" "duplicate"

-- An `@ensures` lambda binder that is neither a parameter nor `result` is still
-- recognized as a postcondition, but warned as unbound at the use site.
#guard_msgs in
#eval runNativeCase "ensures_unbound" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect (f.postconditions.size == 1) s!"expected 1 postcondition, got {f.postconditions.size}"
  expect (warnings.any (·.contains "unbound at the use site"))
    "expected a warning that the `@ensures` binder is unbound at the use site"

-- An `@admit` lambda binder that is neither a parameter nor `result` is still
-- recognized as an admitted postcondition, but warned as unbound at the use site.
#guard_msgs in
#eval runNativeCase "admit_unbound" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect (f.admittedPostconditions.size == 1)
    s!"expected 1 admitted postcondition, got {f.admittedPostconditions.size}"
  expect (warnings.any (·.contains "@admit: lambda parameter 'q' is unbound at the use site"))
    "expected a warning that the `@admit` binder is unbound at the use site"

-- Malformed `@admit` (argument is not a lambda) is a hard error.
#guard_msgs in
#eval expectNativeCaseError "admit_malformed" "expects a lambda"

-- An unexpected keyword on `@requires` (empty allow-list) is a hard error.
#guard_msgs in
#eval expectNativeCaseError "requires_unexpected_kw" "unexpected keyword"

-- A non-string `@ghost(name=…)` is a hard error.
#guard_msgs in
#eval expectNativeCaseError "ghost_nonstring_name" "must be a string literal"

-- `@ghost` without a name= keyword is a hard error.
#guard_msgs in
#eval expectNativeCaseError "ghost_missing_name" "requires a name="

-- `@ghost` with a positional argument is a hard error.
#guard_msgs in
#eval expectNativeCaseError "ghost_positional" "takes no positional arguments"

-- `@invariant(lambda s: …)`: the one parameter, whatever its name, stands for the instance.
#guard_msgs in
#eval runNativeCase "invariant_wrong_binder" fun sigs warnings => do
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  let c ← findClass sigs "C"
  expect (c.invariants.size == 1) s!"expected 1 invariant, got {c.invariants.size}"
  let inv := c.invariants[0]!
  expect (inv.binder == "s" && inv.source == "lambda s: s.x >= 0")
    s!"binder and source: got {inv.binder}, {inv.source}"
  expect ((inv.formula.map (·.softBEq
      (.intGe (.getIndex (.var "s" .none) "x" .none) (.intLit 0 .none) .none))).getD false)
    "the invariant was not translated to `s.x >= 0`"

-- An `@invariant` with two lambdas is an error.
#guard_msgs in
#eval expectNativeCaseError "invariant_two_lambdas"
  "@invariant: takes one lambda; write one decorator per invariant"

-- An `@invariant` lambda with two parameters, or with none, is an error.
#guard_msgs in
#eval expectNativeCaseError "invariant_two_binders"
  "@invariant: the lambda must take exactly one parameter, the instance; it takes 2"

#guard_msgs in
#eval expectNativeCaseError "invariant_no_binder"
  "@invariant: the lambda must take exactly one parameter, the instance; it takes 0"

-- An invariant that doesn't translate keeps its source text, with no formula. A source text
-- keeps its non-ASCII characters.
#guard_msgs in
#eval runNativeCase "invariant_untranslated" fun sigs _ => do
  let c ← findClass sigs "C"
  expect (c.invariants.size == 2) s!"expected 2 invariants, got {c.invariants.size}"
  expect (c.invariants[0]!.formula.isNone
      && c.invariants[0]!.source == "lambda self: self.x.bit_length() > 0")
    s!"invariant 0: {c.invariants[0]!.source}"
  expect ((c.invariants[1]!.formula.map (·.softBEq
      (.not (.enumMember (.getIndex (.var "self" .none) "name" .none) #["é"] .none) .none))).getD false
      && c.invariants[1]!.source == "lambda self: self.name != \"é\"")
    s!"invariant 1: {c.invariants[1]!.source}"

-- A nested class's `@exhaustive` and `@invariant` are read.
#guard_msgs in
#eval runNativeCase "nested_class_decorators" fun sigs warnings => do
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  let outer ← findClass sigs "Outer"
  let some inner := outer.subclasses[0]? | throw <| IO.userError "no nested class"
  expect inner.exhaustive "expected the nested class to be exhaustive"
  expect (inner.invariants.size == 1 && (inner.invariants[0]!.formula.map (·.softBEq
      (.intGe (.getIndex (.var "self" .none) "x" .none) (.intLit 0 .none) .none))).getD false)
    s!"expected the invariant `self.x >= 0`, got {inner.invariants.size}"

-- PySpec records each clause that it drops, with its kind and source text.
#guard_msgs in
#eval runNativeCase "drop_records" fun sigs _ => do
  let f ← findFn sigs "f"
  let got := f.dropped.map fun c => (c.kind.tag, c.source)
  expect (got == #[("assert", "x.bit_length() < 9"), ("requires", "x.bit_length() > 3"),
      ("admit", "result.bit_length() > 0"), ("modifies", "x.bit_length()")])
    s!"dropped clauses: {got}"

-- A call that PySpec reads as `len`, `isinstance`, `all`, `any` or `compile(...).search`, but
-- that has keyword arguments or calls a parameter of that name, means something else in
-- CPython: the assert is recorded as dropped, and stays a precondition for ToLaurel.
#guard_msgs in
#eval runNativeCase "unfaithful_calls" fun sigs warnings => do
  let cases : List (String × Array String) := [
    ("len_kw", #["len(s, x=1) >= 1"]), ("isinstance_kw", #["isinstance(x, int, y=2)"]),
    ("regex_flags", #["not (compile(\"a\", flags=2).search(s) is not None)"]),
    ("regex_pos", #["len(s) >= 5"]), ("all_kw", #["all((x > 0 for x in xs), y=1)"]),
    ("param_len", #["len(s) >= 1"]), ("param_isinstance", #["isinstance(x, int)"]),
    ("param_all", #["all(x > 0 for x in xs)"]), ("param_type", #["isinstance(x, str)"]),
    ("view_kw", #["all(k != \"\" for k in d.keys(x=1))"]), ("loop_view_kw", #["k != \"\""]),
    ("admit_kw", #["len(s, x=1) >= 1"]), ("admit_param_len", #["len(s) >= 1"])]
  for (name, expected) in cases do
    let f ← findFn sigs name
    expect (f.dropped.map (·.source) == expected) s!"{name}: dropped {f.dropped.map (·.source)}"
  -- ToLaurel still reads the call as the builtin: its precondition is wrong there.
  expect ((← findFn sigs "param_len").preconditions.size == 1) "param_len: expected 1 precondition"
  -- An `@admit` is assumed after each call, so it is not kept: it is only recorded.
  for name in ["admit_kw", "admit_param_len"] do
    let a ← findFn sigs name
    expect (a.dropped.map (·.kind.tag) == #["admit"] && a.admittedPostconditions.isEmpty)
      s!"{name}: {a.dropped.map (·.kind.tag)}, {a.admittedPostconditions.size} admitted"
  -- Each `@admit` left out gets a warning.
  let admitWarnings := warnings.filter (·.contains "@admit dropped")
  expect (admitWarnings.size == 2) s!"warnings: {warnings}"
  -- ToLaurel assumes nothing for it.
  let r := Specs.ToLaurel.signaturesToLaurel "unfaithful_calls.py" sigs
    (StrataPython.ModuleName.ofString! "native_cases.unfaithful_calls")
  let procs := r.program.staticProcedures.filter fun p =>
    p.name.text.endsWith "admit_kw" || p.name.text.endsWith "admit_param_len"
  expect (procs.length == 2) s!"expected 2 procedures, got {procs.map (·.name.text)}"
  for proc in procs do
    let text := toString (Strata.Laurel.formatProcedure proc)
    expect ((text.splitOn "admitted postcondition").length == 1) s!"{proc.name.text}: {text}"
  -- An invariant whose meaning differs is recorded as its source text alone.
  let box ← findClass sigs "Box"
  expect (box.invariants.map (·.formula.isNone) == #[true]) "Box: expected an untranslated invariant"

-- Without `from re import compile`, `compile` is the builtin, so the assert is recorded.
#guard_msgs in
#eval runNativeCase "regex_no_import" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.dropped.map (·.source) == #["compile(\"a\").search(s) is not None"])
    s!"dropped: {f.dropped.map (·.source)}"

-- A module binding of a builtin's name, even one that gives no signature, such as `all = None`,
-- makes each assert that calls it recorded.
#guard_msgs in
#eval runNativeCase "module_rebinds_builtin" fun sigs _ => do
  for (name, expected) in [("uses_all", "all(x > 0 for x in xs)"), ("uses_len", "len(s) >= 1"),
      ("uses_compile", "compile(\"a\").search(s) is not None")] do
    let f ← findFn sigs name
    expect (f.dropped.map (·.source) == #[expected]) s!"{name}: dropped {f.dropped.map (·.source)}"

-- A later class, or an import of another name as compile, also replaces re.compile.
#guard_msgs in
#eval runNativeCase "compile_rebound_class" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.dropped.map (·.source) == #["compile(\"a\").search(s) is not None"])
    s!"dropped: {f.dropped.map (·.source)}"

#guard_msgs in
#eval runNativeCase "compile_rebound_import" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.dropped.map (·.source) == #["compile(\"a\").search(s) is not None"])
    s!"dropped: {f.dropped.map (·.source)}"

-- A top-level assignment of `__init__`, which the class body reads as a field or warns on, can
-- still change what a later assert reads, so the assert is recorded as dropped.
#guard_msgs in
#eval runNativeCase "init_assign_taints" fun sigs warnings => do
  let m ← findMethod (← findClass sigs "C") "__init__"
  expect (m.dropped.map (·.source) == #["len(xs) >= 1"]) s!"dropped: {m.dropped.map (·.source)}"
  expect (m.preconditions.size == 1) s!"expected 1 precondition, got {m.preconditions.size}"
  -- The assignment warns once, as an unsupported field, and taints quietly.
  expect (warnings.size == 1 && warnings[0]!.contains "unsupported __init__ assignment target")
    s!"warnings: {warnings}"

-- An assert under an `if` whose condition doesn't translate, or holds a placeholder, is
-- recorded as dropped, and stays a precondition for ToLaurel.
#guard_msgs in
#eval runNativeCase "if_untranslatable" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.dropped.map (·.source) == #["x >= 0", "n >= 1"]) s!"dropped: {f.dropped.map (·.source)}"
  expect (f.preconditions.size == 2) s!"expected 2 preconditions, got {f.preconditions.size}"
  -- As before this record existed: the first assert without its condition, the second under
  -- a condition that holds a placeholder.
  expect (f.preconditions[0]!.formula.softBEq (.intGe (.var "x" .none) (.intLit 0 .none) .none))
    s!"precondition 0: {f.preconditions[0]!.formula}"
  expect (f.preconditions[1]!.formula.softBEq (.implies
      (.pcmp .gt (.var "x" .none) (.placeholder .none) .none)
      (.intGe (.var "n" .none) (.intLit 1 .none) .none) .none))
    s!"precondition 1: {f.preconditions[1]!.formula}"

-- After a statement that PySpec skips and that can change what a later assert means, every
-- later assert is recorded as dropped, and stays a precondition.
#guard_msgs in
#eval runNativeCase "skipped_statements" fun sigs _ => do
  -- Each function: its recorded asserts, and the preconditions it keeps, as before.
  let cases : List (String × Array String × Array String) := [
    ("assign", #["len(s) >= 1", "n >= 1"], #["stringLen(s) >=_int 1", "n >=_int 1"]),
    ("call", #["len(xs) > 5"], #["pcmp(\"gt\", len(xs), 5)"]),
    ("annotated_walrus", #["n >= 1"], #["n >=_int 1"]),
    ("condition_walrus", #["n >= 1"], #["n >=_int 1"]),
    ("rebound_builtin", #["isinstance(s, str)"], #["isinstance(s, \"str\")"]),
    ("untouched", #[], #["n >=_int 1"]),
    ("untranslated_if", #["len(xs) > 5"], #["pcmp(\"gt\", len(xs), 5)"])]
  for (name, expected, kept) in cases do
    let f ← findFn sigs name
    expect (f.dropped.map (·.source) == expected) s!"{name}: dropped {f.dropped.map (·.source)}"
    expect (f.preconditions.map (toString ·.formula) == kept)
      s!"{name}: preconditions {f.preconditions.map (toString ·.formula)}"

-- A loop's target counts as rebound only after the loop; a loop whose body has a statement
-- that PySpec skips has every assert recorded.
#guard_msgs in
#eval runNativeCase "loop_targets" fun sigs _ => do
  let cases : List (String × Array String) := [
    ("after_loop", #["x >= 1"]), ("if_in_for", #[]), ("nested_for", #[]),
    ("inner_shadow", #["x > 0"]), ("loop_carried", #["n > 0"]), ("loop_var_rebound", #["x > 0"]),
    ("untranslated_if_in_loop", #["x > 0"]), ("nested_taint", #["n > 0"]),
    ("sibling_loops", #[]), ("unicode_name", #["ｘ > 0"]),
    ("builtin_target", #["len(s) >= 1"]), ("type_target", #["isinstance(s, str)"]),
    ("inner_rebinds_before", #["y > 0"]), ("if_rebinds_before", #["y > 0"]),
    ("iterable_rebound_later", #["y > 0"]), ("condition_rebound_later", #["x > 0"])]
  for (name, expected) in cases do
    let f ← findFn sigs name
    expect (f.dropped.map (·.source) == expected) s!"{name}: dropped {f.dropped.map (·.source)}"

-- A nest of 20 loops reads its innermost body 21 times, not about 2^20 times, and its assert
-- becomes one precondition under 20 quantifiers. An assignment two loops below an assert still
-- gets the assert recorded as dropped, although the scratch read reads those loops only once.
#guard_msgs in
#eval runNativeCase "deep_loops" fun sigs _ => do
  let f ← findFn sigs "deep"
  let expected := (List.range 20).reverse.foldl (fun acc i => s!"forall(xs, v{i}, {acc})")
    "pcmp(\"gt\", v0, 0)"
  expect f.dropped.isEmpty s!"dropped: {f.dropped.map (·.source)}"
  expect (f.preconditions.map (toString ·.formula) == #[expected])
    s!"preconditions: {f.preconditions.map (toString ·.formula)}"
  let g ← findFn sigs "deep_taint"
  expect (g.dropped.map (·.source) == #["a > 0"]) s!"deep_taint: dropped {g.dropped.map (·.source)}"

-- An `if` over a TypedDict element's field, in a loop, records nothing: the body is read in
-- the loop's context.
#guard_msgs in
#eval runNativeCase "typed_if_in_loop" fun sigs _ => do
  let f ← findFn sigs "f"
  expect f.dropped.isEmpty s!"dropped: {f.dropped.map (·.source)}"
  expect (f.preconditions.map (toString ·.formula) ==
      #["forall(entries, e, enum(e[Kind], [\"big\"]) => e[Size] >=_int 10)"])
    s!"preconditions: {f.preconditions.map (toString ·.formula)}"

-- The lambdas after a decorator's first are recorded as dropped clauses of its kind.
#guard_msgs in
#eval runNativeCase "extra_lambdas" fun sigs _ => do
  let f ← findFn sigs "f"
  let got := f.dropped.map fun c => (c.kind.tag, c.source)
  expect (got == #[("requires", "x < 10"), ("modifies", "x")])
    s!"dropped clauses: {got}"

-- An @ensures that doesn't translate is recorded as dropped.
#guard_msgs in
#eval runNativeCase "ensures_dropped" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.dropped.map (fun c => (c.kind.tag, c.source)) == #[("ensures", "result.bit_length() > 0")])
    s!"dropped clauses: {f.dropped.map (·.source)}"

-- An f-string message keeps each part's source text; a part that doesn't translate keeps
-- only its source text.
#guard_msgs in
#eval runNativeCase "fstring_source" fun sigs _ => do
  let f ← findFn sigs "f"
  let parts := f.preconditions[0]!.message.map fun
    | .str s => s!"str {s}"
    | .expr _ src => s!"expr {src}"
    | .untranslated src => s!"untranslated {src}"
  expect (parts == #["str got ", "expr len(s)", "str  for ", "untranslated s.upper()"])
    s!"message parts: {parts}"

-- `**kw: Unpack[TD]` is recorded as unpacked; `**kw: TD` is not.
#guard_msgs in
#eval runNativeCase "kwargs_unpack" fun sigs _ => do
  let form (name : String) : IO String := do
    match (← findFn sigs name).args.kwargs with
    | some (kn, .unpacked tp) => return s!"{kn}: unpacked {tp}"
    | some (kn, .each tp) => return s!"{kn}: each {tp}"
    | none => return "none"
  let forms ← ["f", "g", "h", "k"].mapM form
  let td := "TypedDict(a : builtins.int)"
  expect (forms == [s!"kw: unpacked {td}", s!"kw: each {td}", s!"kw: unpacked {td}", s!"kw: unpacked {td}"])
    s!"**kw forms: {forms}"

-- Integration: all five native method decorators on one function each populate
-- their own field, with no cross-wiring between the per-kind stores.
#guard_msgs in
#eval runNativeCase "mixed_method" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.preconditions.size == 1) s!"expected 1 precondition, got {f.preconditions.size}"
  expect (f.postconditions.size == 1) s!"expected 1 postcondition, got {f.postconditions.size}"
  expect (f.admittedPostconditions.size == 1)
    s!"expected 1 admitted postcondition, got {f.admittedPostconditions.size}"
  expect (f.modifies.size == 1) s!"expected 1 modifies target, got {f.modifies.size}"
  expect (f.ghosts.size == 1) s!"expected 1 ghost, got {f.ghosts.size}"
  expect (f.ghosts[0]!.name == "g") s!"expected ghost name `g`, got {f.ghosts[0]!.name}"

-- A class-level `@invariant` and a method-level `@requires` are recognized
-- independently: both fields populate.
#guard_msgs in
#eval runNativeCase "class_invariant_with_method_contract" fun sigs _ => do
  let c ← findClass sigs "C"
  expect (c.invariants.size == 1) s!"expected 1 class invariant, got {c.invariants.size}"
  let m ← findMethod c "m"
  expect (m.preconditions.size == 1) s!"expected 1 method precondition, got {m.preconditions.size}"

/-- A warning without its `file:line:col: ` prefix. -/
meta def warningText (w : String) : String :=
  ": ".intercalate ((w.splitOn ": ").drop 1)

-- A stub's `__init__` is read like any other method: the method `__init__` has the
-- typed parameters `region` and `n`, the body asserts and then the `@requires` as
-- preconditions, the `@admit` and the `@modifies` target. The top-level
-- `self.helper = self._Helper()` declares the field `helper`. The assignment nested in
-- the `if` declares no field: it is skipped with a warning, and the assert next to it
-- applies only when `n > 0`. Since that skipped assignment runs before the assert, the assert
-- is also recorded as dropped.
/--
info: program PythonSpecs;
class "C" {
  bases: []
  fields: [
    count : ident("builtins.int")
    helper : ident("native_cases.init_contract._Helper")"_Helper()"
  ]
  classVars: [
  ]
  subclasses: [
    class "_Helper" {
      bases: []
      fields: [
      ]
      classVars: [
      ]
      subclasses: [
      ]
      exhaustive: false
    }
  ]
  exhaustive: false
  function "__init__"{
    args: [
      self : ident("native_cases.init_contract.C") [default: ]
      region : ident("builtins.str") [default: ]
      n : ident("builtins.int") [default: ]
    ]
    kwonly: [
    ]
    return: ident("_types.NoneType")
    overload: false
    preconditions: [
      ensure(stringLen(region) >=_int 1, "region must not be empty")
      ensure(pcmp("gt", n, 0) => n <=_int 3, "n is small")
      ensure(stringLen(region) <=_int 10, )
    ]
    postconditions: [
      admitted stringLen(region) >=_int 2
      dropped "assert" "n <= 3"
    ]
    modifies: [
      (self[count])
    ]
  }
}

warnings: #[skipped Assign in function body]
-/
#guard_msgs in
#eval runNativeCase "init_contract" fun sigs warnings => do
  IO.println (toDDMProgram sigs)
  IO.println s!"warnings: {warnings.map warningText}"

-- The Laurel translation of a stub's `__init__` is a procedure like any other
-- method's: `self` is dropped from its inputs, each declared type, body assert and
-- `@requires` is a `requires` clause, and the `@admit` is a free postcondition.
/--
info: types:
  composite native_cases_init_contract_C { var count: Any var helper: native_cases_init_contract__Helper }
  composite native_cases_init_contract__Helper { }
procedures:
  procedure native_cases_init_contract_C@__init__(region: Any, n: Any)
  returns (result: Any)
  requires Any..isfrom_str(region) summary "declared type of parameter 'region'"
  requires Any..isfrom_int(n) summary "declared type of parameter 'n'"
  requires Any_to_bool(PGe(from_int(Str.Length(Any..as_string!(region))), from_int(1))) summary "region must not be empty"
  requires Any_to_bool(PGt(n, from_int(0))) ==> Any_to_bool(PLe(n, from_int(3))) summary "n is small"
  requires Any_to_bool(PLe(from_int(Str.Length(Any..as_string!(region))), from_int(10))) summary "precondition 2"
  opaque
  free ensures Any_to_bool(PGe(from_int(Str.Length(Any..as_string!(region))), from_int(2))) summary "admitted postcondition of 'native_cases_init_contract_C@__init__'"
  modifies *;
errors: #[]
-/
#guard_msgs in
#eval runNativeCase "init_contract" fun sigs _ => do
  let r := Specs.ToLaurel.signaturesToLaurel "init_contract.py" sigs
    (StrataPython.ModuleName.ofString! "native_cases.init_contract")
  IO.println "types:"
  for td in r.program.types do
    IO.println s!"  {Strata.Laurel.formatTypeDefinition td}"
  IO.println "procedures:"
  for proc in r.program.staticProcedures do
    IO.println s!"  {Strata.Laurel.formatProcedure proc}"
  IO.println s!"errors: {r.errors.map (·.message.message)}"

-- A method with `*args` is a hard error, which rejects the whole model.
#guard_msgs in
#eval expectNativeCaseError "args_method" "m: *args is not supported"

-- A stub `__init__` with `*args` is rejected like any other method.
#guard_msgs in
#eval expectNativeCaseError "args_init" "__init__: *args is not supported"

-- A positional-only parameter is a hard error.
#guard_msgs in
#eval expectNativeCaseError "posonly_function" "f: positional-only parameters are not supported"

-- Type parameters on a function are a hard error.
#guard_msgs in
#eval expectNativeCaseError "def_type_params" "f: type parameters are not supported"

-- Class keywords, a metaclass included, and type parameters on a class are hard errors.
#guard_msgs in
#eval expectNativeCaseError "class_keywords" "C: class keywords, such as metaclass=, are not supported"

#guard_msgs in
#eval expectNativeCaseError "class_metaclass" "C: class keywords, such as metaclass=, are not supported"

#guard_msgs in
#eval expectNativeCaseError "class_type_params" "C: type parameters are not supported"

-- The same holds for a nested class.
#guard_msgs in
#eval expectNativeCaseError "nested_class_keywords"
  "Inner: class keywords, such as metaclass=, are not supported"

#guard_msgs in
#eval expectNativeCaseError "nested_class_metaclass"
  "Inner: class keywords, such as metaclass=, are not supported"

#guard_msgs in
#eval expectNativeCaseError "nested_class_type_params" "Inner: type parameters are not supported"

-- The translation goes on after a class that it rejects: the function after the class is read,
-- and its own error is reported too.
/-- info: [true, true] -/
#guard_msgs in
#eval do
  let some e ← nativeCaseError "class_keywords_then_fn" | return
  IO.println [e.contains "C: class keywords, such as metaclass=, are not supported",
    e.contains "g: positional-only parameters are not supported"]

/-- The errors that `pySpecArg` reports for the parameter `x: int`, built by hand
    with the given source ranges and type comment. -/
meta def pySpecArgErrors (loc typeLoc : SourceRange) (comment : Option String) :
    IO (Array String) := do
  let r : SourceRange := { start := ⟨1⟩, stop := ⟨2⟩ }
  let intType : expr SourceRange := .Name r ⟨r, "int"⟩ (.Load r)
  let a : arg SourceRange := .mk_arg loc ⟨r, "x"⟩ ⟨typeLoc, some intType⟩
    ⟨r, comment.map (⟨r, ·⟩)⟩
  let ctx : PySpecContext := {
    eventSet := {}, pythonCmd := "", dialectFile := "", pythonFile := "t.py",
    strataDir := "", baseSearchPath := "", currentModulePrefix := none,
    fileMapsRef := ← IO.mkRef {}, currentModule := .ofString! "t" }
  let (_, s) ← (pySpecArg {} none a none).run ctx |>.run { errors := #[], warnings := #[] }
  return s.errors.map (·.message.message)

-- `pySpecArg` accepts a well-formed parameter. It reports a parameter without a
-- source range, an annotation with a source range, and a type comment.
/--
info: #[]
#[internal: argument x has no source location]
#[internal: the annotation of argument x has a source location]
#[x: type comments are not supported]
-/
#guard_msgs in
#eval do
  let r : SourceRange := { start := ⟨1⟩, stop := ⟨2⟩ }
  IO.println (← pySpecArgErrors r default none)
  IO.println (← pySpecArgErrors default default none)
  IO.println (← pySpecArgErrors r r none)
  IO.println (← pySpecArgErrors r default (some "int"))

/-- The errors that `translate` reports for the module body `body`. -/
meta def translateErrors (body : Array (stmt SourceRange)) : IO (Array String) := do
  let ctx : PySpecContext := {
    eventSet := {}, pythonCmd := "", dialectFile := "", pythonFile := "t.py",
    strataDir := "", baseSearchPath := "", currentModulePrefix := none,
    fileMapsRef := ← IO.mkRef {}, currentModule := .ofString! "t" }
  let (_, s) ← (translate body).run ctx |>.run { errors := #[], warnings := #[] }
  return s.errors.map (·.message.message)

/-- The errors that `translate` reports for the stub `def f(): ...`, built by hand with the
    given source range on each list or optional field, and the given type comment. -/
meta def functionDefErrors (fieldLoc : SourceRange) (comment : Option String) :
    IO (Array String) := do
  let r : SourceRange := { start := ⟨1⟩, stop := ⟨2⟩ }
  let noArgs : arguments SourceRange :=
    .mk_arguments r ⟨default, #[]⟩ ⟨default, #[]⟩ ⟨default, none⟩ ⟨default, #[]⟩
      ⟨default, #[]⟩ ⟨default, none⟩ ⟨default, #[]⟩
  let ellipsis : stmt SourceRange := .Expr r (.Constant r (.ConEllipsis r) ⟨default, none⟩)
  translateErrors #[.FunctionDef r ⟨r, "f"⟩ noArgs ⟨fieldLoc, #[ellipsis]⟩ ⟨fieldLoc, #[]⟩
    ⟨fieldLoc, none⟩ ⟨fieldLoc, comment.map (⟨r, ·⟩)⟩ ⟨fieldLoc, #[]⟩]

-- `translate` accepts a well-formed stub function. It reports a source range on a list or
-- optional field of the function, and a type comment, which the Python parser never gives.
/--
info: #[]
#[internal: the body of function f has a source location, internal: the decorator list of function f has a source location, internal: the return annotation of function f has a source location, internal: the type comment of function f has a source location, internal: the type parameter list of function f has a source location]
#[f: type comments are not supported]
-/
#guard_msgs in
#eval do
  let r : SourceRange := { start := ⟨1⟩, stop := ⟨2⟩ }
  IO.println (← functionDefErrors default none)
  IO.println (← functionDefErrors r none)
  IO.println (← functionDefErrors default (some "() -> None"))

-- `translate` accepts a well-formed `class C: pass`, and it reports a source range on the
-- class's name, which the Python parser never gives.
/--
info: #[]
#[internal: the name of class C has a source location]
-/
#guard_msgs in
#eval do
  let r : SourceRange := { start := ⟨1⟩, stop := ⟨2⟩ }
  let classC (nameLoc : SourceRange) : stmt SourceRange :=
    .ClassDef r ⟨nameLoc, "C"⟩ ⟨default, #[]⟩ ⟨default, #[]⟩ ⟨default, #[.Pass r]⟩
      ⟨default, #[]⟩ ⟨default, #[]⟩
  IO.println (← translateErrors #[classC default])
  IO.println (← translateErrors #[classC r])

/-- Print each class's methods with their parameters and `@overload` marks, then the
    Laurel procedures, the Laurel errors and the parser's warnings of the native case
    `stem`. -/
meta def printMethodsAndProcedures (stem : String) : IO Unit :=
  runNativeCase stem fun sigs warnings => do
    for sig in sigs do
      if let .classDef c := sig then
        let shown := c.methods.toList.map fun m =>
          let params := ", ".intercalate (m.args.args.toList.map (·.name))
          s!"{if m.isOverload then "@overload " else ""}{m.name}({params})"
        IO.println s!"class {c.name}: {shown}"
    let r := Specs.ToLaurel.signaturesToLaurel s!"{stem}.py" sigs
      (StrataPython.ModuleName.ofString! s!"native_cases.{stem}")
    IO.println s!"procedures: {r.program.staticProcedures.map (·.name.text)}"
    IO.println "errors:"
    for e in r.errors do
      IO.println s!"  {e.message.kind.category}: {e.message.message}"
    IO.println s!"warnings: {warnings.map warningText}"

-- The `@overload` stubs of `__init__` are recorded, and they get no Laurel procedure,
-- as top-level `@overload` stubs get none.
/--
info: class C: [@overload __init__(self, x), @overload __init__(self, x)]
procedures: []
errors:
warnings: #[]
-/
#guard_msgs in
#eval printMethodsAndProcedures "overload_init"

-- The `@overload` stubs of a method are recorded, and they get no Laurel procedure.
-- A plain definition of the same name, and any other method, get one.
/--
info: class C: [@overload m(self, x), @overload m(self, x), n(self)]
class D: [@overload m(self, x), @overload m(self, x), m(self, x)]
procedures: [native_cases_overload_method_C@n, native_cases_overload_method_D@m]
errors:
warnings: #[]
-/
#guard_msgs in
#eval printMethodsAndProcedures "overload_method"

-- A class defines each method name at most once without `@overload`.
#guard_msgs in
#eval expectNativeCaseError "duplicate_init" "C.__init__ is already defined"

#guard_msgs in
#eval expectNativeCaseError "duplicate_method" "C.m is already defined"

-- A stub's `__init__` follows the rules of every method: a default other than `None`
-- is a hard error.
#guard_msgs in
#eval expectNativeCaseError "init_default" "Unexpected value Python.Constant(Python.ConPos(0)"

-- Each contract on an `@overload` stub of a method (`@requires`, `@ensures`, `@admit`,
-- `@modifies`, `@ghost`) is rejected, since the stub gets no Laurel procedure that
-- could carry it. Stubs with only a signature still load (`overload_method` above).
/--
info: class P: [@overload m(self, x), @overload m(self, x)]
procedures: []
errors:
  unsupportedOverloadContract: A precondition (@requires or assert) is not supported on @overload stub 'P.m': x >=_int 0. No procedure is generated for it, so the precondition would be silently dropped. Attach the contract to a non-overload declaration instead.
  unsupportedPostcondition: Modeled @ensures cannot be verified for 'P.m': result >=_int 0. An @overload stub is a dispatch-only declaration; no procedure is generated for it, so the postcondition would be silently dropped. Attach the contract to a non-overload declaration instead.
  unsupportedAdmit: @admit is not supported on @overload stub 'P.m': pcmp("eq", result, 7). No procedure is generated for a dispatch-only declaration, so there is nothing to carry the assumed postcondition. Attach the @admit to a non-overload declaration instead.
  unsupportedOverloadContract: @modifies is not supported on @overload stub 'P.m': x. No procedure is generated for it, so the frame would be silently dropped. Attach the contract to a non-overload declaration instead.
  unsupportedOverloadContract: @ghost is not supported on @overload stub 'P.m': g. No procedure is generated for it, so the ghost would be silently dropped. Attach it to a non-overload declaration instead.
warnings: #[]
-/
#guard_msgs in
#eval printMethodsAndProcedures "overload_method_requires"

-- A stub whose body is not `...` gets a warning, once per such stub.
#guard_msgs in
#eval runNativeCase "overload_body_pass" fun _ warnings => do
  let n := (warnings.filter (·.contains "overload body is not `...`")).size
  expect (n == 1) s!"warnings: {warnings}"

-- The parser does not read the body of an `@overload` stub, so an assert in it is a
-- hard error.
#guard_msgs in
#eval expectNativeCaseError "overload_method_assert"
  "P.m: an @overload stub cannot have assert, if or for statements"

-- The same holds for a stub of a top-level function.
#guard_msgs in
#eval expectNativeCaseError "overload_function_assert"
  "f: an @overload stub cannot have assert, if or for statements"

-- An assert in an `@overload` stub's body is a hard error at any depth, on both paths. Each
-- stub of `overload_nested_assert` nests one assert in another kind of block, except
-- `no_assert`.
/--
info: [in_while, in_while_else, in_with, in_try, in_handler, in_try_else, in_finally, in_try_star, in_match, in_def, in_class, in_async_for, in_async_with, in_async_def, P.m]
-/
#guard_msgs in
#eval do
  let some e ← nativeCaseError "overload_nested_assert" | return
  let stubs := ["in_while", "in_while_else", "in_with", "in_try", "in_handler", "in_try_else",
    "in_finally", "in_try_star", "in_match", "in_def", "in_class", "in_async_for",
    "in_async_with", "in_async_def", "no_assert", "P.m"]
  IO.println <| stubs.filter fun n =>
    e.contains s!" {n}: an @overload stub cannot have assert, if or for statements"

-- Two `@overload` stubs of `__init__` that both assign `self.h = self._H()` declare
-- the field `h` once.
/--
info: fields: [h = _H()]
warnings: #[]
-/
#guard_msgs in
#eval runNativeCase "overload_init_fields" fun sigs warnings => do
  let c ← findClass sigs "C"
  IO.println s!"fields: {c.fields.toList.map fun f => s!"{f.name} = {f.initCall?.getD "-"}"}"
  IO.println s!"warnings: {warnings.map warningText}"

-- Two `@overload` stubs of `__init__` that assign one field different classes are a
-- hard error.
#guard_msgs in
#eval expectNativeCaseError "overload_init_field_conflict"
  "C.__init__ assigns self.h both _H() and _G()"

-- A Dict[int, _] quantifier is rejected because the logical model has string keys.
#guard_msgs in
#eval expectNativeCaseError "requires_int_dict_quant"
  "dict quantifier requires str keys"

-- Literal string keys are str at runtime, so the dict quantifier is accepted.
#guard_msgs in
#eval runNativeCase "requires_literal_dict_quant" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.preconditions.size == 1) s!"expected 1 precondition, got {f.preconditions.size}"

-- Non-TypedDict `**kwargs` are rejected with a fatal user-code error, so a
-- contract referencing them cannot be silently weakened.
#guard_msgs in
#eval runNativeCase "requires_nontypeddict_kwargs" fun sigs _ => do
  let lowered := Specs.ToLaurel.signaturesToLaurel
    (testDir / "native_cases" / "requires_nontypeddict_kwargs.py") sigs
    (StrataPython.ModuleName.ofString! "native_cases.requires_nontypeddict_kwargs")
  let messages := lowered.errors.map (·.message.message)
  let expected := #[
    "**kw must use Unpack[TypedDict], got 'builtins.int'; **kw cannot be modeled",
    "Unknown identifier 'kw' in 'native_cases_requires_nontypeddict_kwargs_h'"]
  expect (messages == expected)
    s!"expected exactly the kwargs drop and dangling identifier errors, got {messages}"

/-! ## `OLD(expr)` recognition and rejection -/

-- `OLD` is a generic expression wrapper accepted by verified post-state predicates.
#guard_msgs in
#eval runNativeCase "old_ensures" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.postconditions.size == 1) s!"expected 1 postcondition, got {f.postconditions.size}"
  expect (f.postconditions[0]!.softBEq
            (.intGe (.old (.var "x" .none) .none) (.var "x" .none) .none))
    "postcondition formula did not match OLD(x) >= x"

-- Admitted post-state predicates have the same expression semantics as @ensures.
#guard_msgs in
#eval runNativeCase "old_admit" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.admittedPostconditions.size == 1)
    s!"expected 1 admitted postcondition, got {f.admittedPostconditions.size}"
  expect (f.admittedPostconditions[0]!.softBEq
            (.intGe (.var "result" .none) (.old (.var "x" .none) .none) .none))
    "admitted postcondition did not match result >= OLD(x)"

-- OLD in roles without post-state semantics is a hard error.
#guard_msgs in
#eval expectNativeCaseError "old_in_requires" "only allowed in post-state predicates"

#guard_msgs in
#eval expectNativeCaseError "old_in_assert" "only allowed in post-state predicates"

#guard_msgs in
#eval expectNativeCaseError "old_in_modifies" "only allowed in post-state predicates"

#guard_msgs in
#eval expectNativeCaseError "old_in_ghost" "only allowed in post-state predicates"

#guard_msgs in
#eval expectNativeCaseError "old_in_invariant" "only allowed in post-state predicates"

-- OLD with wrong arity is a hard error.
#guard_msgs in
#eval expectNativeCaseError "old_arity" "OLD expected 1 argument"

-- OLD(result) is a hard error (result doesn't exist in the pre-state).
#guard_msgs in
#eval expectNativeCaseError "old_result" "does not exist in the pre-state"

-- A quantifier binder named `result` shadows the post-state result binder.
#guard_msgs in
#eval runNativeCase "old_result_shadowed" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.admittedPostconditions.size == 1)
    s!"expected 1 admitted postcondition, got {f.admittedPostconditions.size}"
  expect (f.admittedPostconditions[0]!.softBEq
            (.old
              (.quantifier .exists (.overList "result") (.var "xs" .none)
                (.intGe (.var "result" .none) (.intLit 0 .none) .none) .none)
              .none))
    "quantifier-local result was confused with the post-state result binder"

-- Free uses of the post-state result remain invalid inside quantifiers.
#guard_msgs in
#eval expectNativeCaseError "old_result_free_body" "does not exist in the pre-state"

#guard_msgs in
#eval expectNativeCaseError "old_result_free_collection" "does not exist in the pre-state"

-- OLD does not make nonnumeric post-state orderings valid.
#guard_msgs in
#eval runNativeCase "old_nonnumeric" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect (f.admittedPostconditions.size == 0)
    s!"expected unsupported comparison to be dropped, got {f.admittedPostconditions.size}"
  expect (warnings.any (·.contains "unsupported comparison"))
    "expected an unsupported-comparison warning"

-- A bare `OLD` (not applied) is a hard error: OLD must be called.
#guard_msgs in
#eval expectNativeCaseError "old_bare" "must be called"

-- Nested OLD is structurally preserved; Laurel owns normalization/diagnostics.
#guard_msgs in
#eval runNativeCase "old_nested" fun sigs _ => do
  let f ← findFn sigs "f"
  expect (f.admittedPostconditions.size == 1)
    s!"expected 1 admitted postcondition, got {f.admittedPostconditions.size}"
  expect (f.admittedPostconditions[0]!.softBEq
            (.intGe (.old (.old (.var "x" .none) .none) .none) (.var "x" .none) .none))
    "nested OLD wrappers were not preserved structurally"

-- OLD with a keyword argument is a hard error.
#guard_msgs in
#eval expectNativeCaseError "old_kwargs" "no keyword arguments"

-- Method receiver fields are rejected during recognition because Laurel method
-- procedures do not retain the receiver as an input.
#guard_msgs in
#eval runNativeCase "old_field" fun sigs warnings => do
  let m ← findMethod (← findClass sigs "C") "m"
  expect m.admittedPostconditions.isEmpty
    s!"expected receiver contract to be dropped, got {m.admittedPostconditions.size}"
  expect (warnings.any (·.contains "method receiver field access"))
    "expected an unsupported method-receiver warning"
  let lowered := Specs.ToLaurel.signaturesToLaurel
    (testDir / "native_cases" / "old_field.py") sigs
    (StrataPython.ModuleName.ofString! "native_cases.old_field")
  expect lowered.errors.isEmpty
    s!"receiver rejection should prevent Laurel errors, got {lowered.errors.size}"
  expect (m.dropped.map (fun c => (c.kind.tag, c.source)) == #[("admit", "self.x >= OLD(self.x)")])
    s!"expected the dropped @admit to be recorded, got {m.dropped.map (·.source)}"

-- Exercise the symmetric receiver rejection for <=.
#guard_msgs in
#eval runNativeCase "old_field_le" fun sigs warnings => do
  let m ← findMethod (← findClass sigs "C") "m"
  expect m.admittedPostconditions.isEmpty
    s!"expected receiver contract to be dropped, got {m.admittedPostconditions.size}"
  expect (warnings.any (·.contains "method receiver field access"))
    "expected an unsupported method-receiver warning"

-- A quantifier binder may shadow the method receiver name. Its field reads are
-- local to the quantifier and remain lowerable.
#guard_msgs in
#eval runNativeCase "old_field_receiver_shadowed" fun sigs warnings => do
  let m ← findMethod (← findClass sigs "C") "m"
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  expect (m.admittedPostconditions.size == 1)
    s!"expected 1 admitted postcondition, got {m.admittedPostconditions.size}"
  expect (m.admittedPostconditions[0]!.softBEq
            (.quantifier .forall (.overList "self") (.var "xs" .none)
              (.intGe
                (.getIndex (.var "self" .none) "x" .none)
                (.intLit 0 .none)
                .none)
              .none))
    "quantifier-local self was confused with the method receiver"
  let lowered := Specs.ToLaurel.signaturesToLaurel
    (testDir / "native_cases" / "old_field_receiver_shadowed.py") sigs
    (StrataPython.ModuleName.ofString! "native_cases.old_field_receiver_shadowed")
  expect lowered.errors.isEmpty
    s!"shadowed receiver failed Laurel lowering with {lowered.errors.size} errors"

-- Non-receiver field reads remain supported. Unknown field types use a generic
-- runtime comparison rather than claiming integer semantics.
#guard_msgs in
#eval runNativeCase "old_field_arg" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  expect (f.admittedPostconditions.size == 1)
    s!"expected 1 admitted postcondition, got {f.admittedPostconditions.size}"
  expect (f.admittedPostconditions[0]!.softBEq
            (.pcmp .ge
              (.getIndex (.var "obj" .none) "value" .none)
              (.old (.getIndex (.var "obj" .none) "value" .none) .none)
              .none))
    "admitted postcondition did not preserve generic field comparison"
  let lowered := Specs.ToLaurel.signaturesToLaurel
    (testDir / "native_cases" / "old_field_arg.py") sigs
    (StrataPython.ModuleName.ofString! "native_cases.old_field_arg")
  expect lowered.errors.isEmpty
    s!"generic field comparison failed Laurel lowering with {lowered.errors.size} errors"

-- Exercise the symmetric generic <= fallback.
#guard_msgs in
#eval runNativeCase "old_field_arg_le" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect warnings.isEmpty s!"expected no warnings, got {warnings}"
  expect (f.admittedPostconditions.size == 1)
    s!"expected 1 admitted postcondition, got {f.admittedPostconditions.size}"
  expect (f.admittedPostconditions[0]!.softBEq
            (.pcmp .le
              (.getIndex (.var "obj" .none) "value" .none)
              (.old (.getIndex (.var "obj" .none) "value" .none) .none)
              .none))
    "admitted postcondition did not preserve generic <= field comparison"
  let lowered := Specs.ToLaurel.signaturesToLaurel
    (testDir / "native_cases" / "old_field_arg_le.py") sigs
    (StrataPython.ModuleName.ofString! "native_cases.old_field_arg_le")
  expect lowered.errors.isEmpty
    s!"generic <= field comparison failed Laurel lowering with {lowered.errors.size} errors"

-- The generic fallback requires two field reads; a field compared with a bare
-- variable remains unsupported.
#guard_msgs in
#eval runNativeCase "old_field_mixed" fun sigs warnings => do
  let ge ← findFn sigs "f_ge"
  let le ← findFn sigs "f_le"
  expect ge.admittedPostconditions.isEmpty
    s!"expected mixed >= comparison to be dropped, got {ge.admittedPostconditions.size}"
  expect le.admittedPostconditions.isEmpty
    s!"expected mixed <= comparison to be dropped, got {le.admittedPostconditions.size}"
  let unsupported := warnings.filter (·.contains "unsupported comparison")
  expect (unsupported.size == 2)
    s!"expected 2 unsupported-comparison warnings, got {unsupported.size}"

/-- Test that recoverable unsupported patterns emit warnings without blocking output. -/
def warningTestCase : IO Unit := withPython fun pythonCmd => do
  IO.FS.withTempFile fun _handle dialectFile => do
    IO.FS.writeBinFile dialectFile StrataPython.Python.toIon
    IO.FS.withTempDir fun strataDir => do
      let r ←
        translateFile
          (pythonCmd := toString pythonCmd)
          (dialectFile := dialectFile)
          (strataDir := strataDir)
          (pythonFile := testDir / "warnings.py")
          (searchPath := testDir)
          (.ofComponent (.ofString "warnings"))
          |>.toBaseIO
      match r with
      | .ok (sigs, warnings) =>
        if sigs.isEmpty then
          throw <| IO.userError "Expected signatures from warnings.py but got none"
        let loopWithDocstring ← findFn sigs "for_loop_with_docstring"
        if loopWithDocstring.preconditions.size != 1 then
          throw <| IO.userError
            s!"Expected the legacy loop with a docstring to retain 1 precondition, got \
               {loopWithDocstring.preconditions.size}"
        -- A constant in a loop's body changes nothing, so nothing is recorded as dropped.
        unless loopWithDocstring.dropped.isEmpty do
          throw <| IO.userError s!"Expected no dropped clause for the loop with a docstring"
        let expectedWarnings := #[
          "unsupported __init__ assignment",
          "skipped Assign in function body",
          "skipped Expr in function body"
        ]
        for expected in expectedWarnings do
          if !warnings.any (·.contains expected) then
            let warnStr := warnings.foldl (init := "") fun acc w => s!"{acc}\n  {w}"
            throw <| IO.userError
              s!"Missing expected warning containing \"{expected}\". Actual warnings:{warnStr}"
        -- eq_bad_rhs must warn exactly once: a duplicated warning means the Eq
        -- fall-through is re-translating the unsupported right side.
        let unsupportedRhs := warnings.filter fun w =>
          w.contains "unsupported expression" && w.contains "bit_length"
        if unsupportedRhs.size != 1 then
          let warnStr := unsupportedRhs.foldl (init := "") fun acc w => s!"{acc}\n  {w}"
          throw <| IO.userError
            s!"Expected exactly 1 unsupported-rhs warning for eq_bad_rhs, \
               got {unsupportedRhs.size}:{warnStr}"
      | .error e =>
        throw <| IO.userError e

#guard_msgs in
#eval warningTestCase

/-- Unsupported quantifier shapes must abort PySpec translation rather than
    silently weakening the generated contract. One fixture covers each refusal
    branch for expression- and statement-form quantifiers. -/
def quantifierErrorTestCase : IO Unit := withPython fun pythonCmd => do
  IO.FS.withTempFile fun _handle dialectFile => do
    IO.FS.writeBinFile dialectFile StrataPython.Python.toIon
    IO.FS.withTempDir fun strataDir => do
      let r ←
        translateFile
          (pythonCmd := toString pythonCmd)
          (dialectFile := dialectFile)
          (strataDir := strataDir)
          (pythonFile := testDir / "quantifier_errors.py")
          (searchPath := testDir)
          (.ofComponent (.ofString "quantifier_errors"))
          |>.toBaseIO
      match r with
      | .ok _ =>
        throw <| IO.userError "Expected unsupported quantifiers to produce hard errors"
      | .error e =>
        let expectedErrors := #[
          ("any: iterable type is not a supported collection", 1),
          ("any: iterable could not be translated", 1),
          ("any: only `any(body for x in iterable)` is supported", 1),
          ("any: argument must be a generator expression", 1),
          ("any: exactly one `for` clause is supported", 1),
          ("any: list quantifier expects a single loop variable", 1),
          ("any: dict items quantifier expects `for k, v in d.items()`", 1),
          ("all: at most one `if` clause is supported", 1),
          ("any: quantifier body could not be translated", 2),
          ("all: quantifier guard could not be translated", 2),
          ("For: iterable type is not a supported collection", 1),
          ("For: iterable could not be translated", 1),
          ("For: loop body could not be fully translated", 3),
          ("For: else clause not supported", 1)
        ]
        for (expected, expectedCount) in expectedErrors do
          let actualCount := (e.splitOn expected).length - 1
          unless actualCount == expectedCount do
            throw <| IO.userError
              s!"Expected exactly {expectedCount} hard error(s) containing \"{expected}\", got {actualCount}. Actual errors:\n{e}"

#guard_msgs in
#eval quantifierErrorTestCase

/-- String-key maps cannot faithfully represent `Dict[int, _]` quantifiers. -/
private def dictIntKeyErrorTestCase : IO Unit := withPython fun pythonCmd => do
  IO.FS.withTempFile fun _handle dialectFile => do
    IO.FS.writeBinFile dialectFile StrataPython.Python.toIon
    IO.FS.withTempDir fun strataDir => do
      let r ←
        translateFile
          (pythonCmd := toString pythonCmd)
          (dialectFile := dialectFile)
          (strataDir := strataDir)
          (pythonFile := testDir / "dict_int_key_warn.py")
          (searchPath := testDir)
          (.ofComponent (.ofString "dict_int_key_warn"))
          |>.toBaseIO
      match r with
      | .ok _ =>
        throw <| IO.userError "expected Dict[int, _] quantifiers to be rejected"
      | .error e =>
        let actualCount := (e.splitOn "dict quantifier requires str keys").length - 1
        unless actualCount == 2 do
          throw <| IO.userError
            s!"expected 2 dictionary-key errors, got {actualCount}. Actual errors:\n{e}"

#guard_msgs in
#eval dictIntKeyErrorTestCase

/-- A dynamic subscript on a non-dict subject warns about the subject, not the key. -/
private def listSubscriptWarnTestCase : IO Unit := withPython fun pythonCmd => do
  IO.FS.withTempFile fun _handle dialectFile => do
    IO.FS.writeBinFile dialectFile StrataPython.Python.toIon
    IO.FS.withTempDir fun strataDir => do
      let r ←
        translateFile
          (pythonCmd := toString pythonCmd)
          (dialectFile := dialectFile)
          (strataDir := strataDir)
          (pythonFile := testDir / "list_subscript_warn.py")
          (searchPath := testDir)
          (.ofComponent (.ofString "list_subscript_warn"))
          |>.toBaseIO
      match r with
      | .ok (_sigs, warnings) =>
        unless warnings.size == 3 do
          throw <| IO.userError s!"expected exactly 3 warnings, got {warnings.size}:\n  {warnings}"
        let expected := #[
          ("subscript subject is not a string-keyed Dict/Mapping/TypedDict", 1),
          ("dictionary subscript key must have type str", 0),
          ("unsupported comparison", 1),
          ("unsupported expression in assert; dropped", 1)]
        for (needle, expectedCount) in expected do
          let actualCount := warnings.filter (·.contains needle) |>.size
          unless actualCount == expectedCount do
            throw <| IO.userError
              s!"expected {expectedCount} warning(s) containing \"{needle}\", got {actualCount}:\n  {warnings}"
      | .error e => throw <| IO.userError e

#guard_msgs in
#eval listSubscriptWarnTestCase


meta def testNegRoundTrip (v : Nat) : Bool :=
  DDM.Int.ofDDM (.negInt SourceRange.none ⟨.none, v⟩) = Int.negOfNat v

#guard testNegRoundTrip 0
#guard testNegRoundTrip 1

def testIntRoundTrip (v : Int) : Bool :=
  DDM.Int.ofDDM (toDDMInt SourceRange.none v) = v

#guard testIntRoundTrip 0
#guard testIntRoundTrip 1
#guard testIntRoundTrip (-1)
#guard testIntRoundTrip (42)
#guard testIntRoundTrip (-100)

/-- `SourceRange` tag for the round-trip samples. -/
def rtLoc : SourceRange := .none

/-- Round-trip a `SpecExpr` through `toDDM` then `fromDDM`. -/
def rtSpecExpr (e : SpecExpr) : SpecExpr := e.toDDM.fromDDM

/-- One representative `SpecExpr` per constructor. -/
def specExprSamples : List (String × SpecExpr) :=
  let x  := SpecExpr.var "x" rtLoc
  let y  := SpecExpr.var "y" rtLoc
  let i1 := SpecExpr.intLit 1 rtLoc
  let bt := SpecExpr.boolLit true rtLoc
  let bf := SpecExpr.boolLit false rtLoc
  [ ("placeholder",  .placeholder rtLoc),
    ("var",          x),
    ("old",          .old x rtLoc),
    ("getIndex",     .getIndex x "f" rtLoc),
    ("isInstanceOf", .isInstanceOf x "str" rtLoc),
    ("stringLen",    .stringLen x rtLoc),
    ("len",          .len x rtLoc),
    ("intLit",       i1),
    ("boolLit",      bt),
    ("noneLit",      .noneLit rtLoc),
    ("intGe",        .intGe x i1 rtLoc),
    ("intLe",        .intLe x i1 rtLoc),
    ("eq",           .pcmp .eq x y rtLoc),
    ("add",          .add x y rtLoc),
    ("sub",          .sub x y rtLoc),
    ("mul",          .mul x y rtLoc),
    ("floorDiv",     .floorDiv x y rtLoc),
    ("mod",          .mod x y rtLoc),
    ("pow",          .pow x y rtLoc),
    ("neg",          .neg x rtLoc),
    ("and",          .and bt bf rtLoc),
    ("or",           .or bt bf rtLoc),
    ("pcmp",         .pcmp .isIn x y rtLoc),
    ("floatLit",     .floatLit "3.14" rtLoc),
    ("floatGe",      .floatGe x (.floatLit "0.0" rtLoc) rtLoc),
    ("floatLe",      .floatLe x (.floatLit "1.0" rtLoc) rtLoc),
    ("enumMember",   .enumMember x #["A", "B"] rtLoc),
    ("regexMatch",   .regexMatch x "^a+$" rtLoc),
    ("containsKey",  .containsKey x "k" rtLoc),
    ("implies",      .implies bt bf rtLoc),
    ("not",          .not bt rtLoc),
    ("forallList",   .quantifier .forall (.overList "i") x bt rtLoc),
    ("forallDict",   .quantifier .forall (.overDictItems "k" "val") x bt rtLoc),
    ("forallKeys",   .quantifier .forall (.overDictKeys "k") x bt rtLoc),
    ("forallValues", .quantifier .forall (.overDictValues "val") x bt rtLoc),
    ("existsList",   .quantifier .exists (.overList "i") x bt rtLoc),
    ("existsKeys",   .quantifier .exists (.overDictKeys "k") x bt rtLoc),
    ("existsValues", .quantifier .exists (.overDictValues "val") x bt rtLoc),
    -- Surface form: `any(P(k, val) for k, val in d.items())`.
    ("existsDict",   .quantifier .exists (.overDictItems "k" "val") x bt rtLoc) ]

/-- DDM round-trip regression: every `SpecExpr` ctor must survive `toDDM`/`fromDDM` up to `softBEq`. -/
def specExprRoundTripTest : IO Unit := do
  for (name, e) in specExprSamples do
    let e' := rtSpecExpr e
    unless e'.softBEq e do
      throw <| IO.userError s!"round-trip mismatch for '{name}': {e} -> {e'}"

#guard_msgs in
#eval specExprRoundTripTest

/-- DDM `toDDM` → `fromDDM` round-trip for the contract fields. The recognition
    tests above never cross the DDM boundary, so a regression that dropped a
    (de)serialization clause would leave them green; this exercises the boundary
    directly and asserts field counts and key contents survive. -/
meta def serdeRoundTripTest : IO Unit := do
  let fd : Specs.FunctionDecl := {
    loc := .none
    nameLoc := .none
    name := "f"
    args := { args := #[], kwonly := #[] }
    returnType := SpecType.noneType .none
    isOverload := false
    preconditions := #[{ message := #[], formula := .intGe (.var "x" .none) (.intLit 0 .none) .none }]
    postconditions := #[.intGe (.var "result" .none) (.intLit 0 .none) .none]
    admittedPostconditions := #[
      .intGe (.var "result" .none) (.old (.var "x" .none) .none) .none
    ]
    raisedPostconditions := #[.intGe (.var "exc" .none) (.old (.var "x" .none) .none) .none]
    modifies := #[.var "self_x" .none]
    ghosts := #[{ name := "g", type := some (SpecType.ident .none .builtinsInt),
                  init := some (.intLit 7 .none), loc := .none }]
  }
  let fd' ← match DDM.FunDecl.fromDDM (FunctionDecl.toDDM fd) with
    | .ok r => pure r
    | .error (_, msg) => throw <| IO.userError s!"FunDecl.fromDDM failed: {msg}"
  -- The DDM boundary accepts an optional `snapshots` clause for wire
  -- compatibility and intentionally discards its contents.
  let legacyDDM := match FunctionDecl.toDDM fd with
    | .mkFunDecl loc name args kwonly kwargs returnType isOverload
        preconditions postconditions _snapshots modifiesClause ghosts =>
      .mkFunDecl loc name args kwonly kwargs returnType isOverload
        preconditions postconditions
        ⟨.none, some (.mkSnapshotsClause .none ⟨.none, #[
          .mkSnapshotDecl .none ⟨.none, "v0"⟩ (SpecExpr.var "x" .none).toDDM
        ]⟩)⟩
        modifiesClause ghosts
  let legacyFd ← match DDM.FunDecl.fromDDM legacyDDM with
    | .ok r => pure r
    | .error (_, msg) => throw <| IO.userError s!"legacy FunDecl.fromDDM failed: {msg}"
  expect (legacyFd.name == fd.name) "legacy snapshots clause corrupted function declaration"
  expect (legacyFd.postconditions.size == fd.postconditions.size)
    "legacy snapshots clause corrupted postconditions"
  expect (legacyFd.postconditions[0]!.softBEq fd.postconditions[0]!)
    "legacy snapshots clause corrupted postcondition formula content"
  expect (legacyFd.admittedPostconditions.size == fd.admittedPostconditions.size)
    "legacy snapshots clause corrupted admitted postconditions"
  expect (legacyFd.admittedPostconditions[0]!.softBEq fd.admittedPostconditions[0]!)
    "legacy snapshots clause corrupted admitted postcondition formula content"
  expect (fd'.preconditions.size == 1) s!"round-trip dropped preconditions: got {fd'.preconditions.size}"
  expect (fd'.preconditions[0]!.formula.softBEq (.intGe (.var "x" .none) (.intLit 0 .none) .none))
    "round-trip corrupted precondition formula"
  expect (fd'.postconditions.size == 1) s!"round-trip dropped postconditions: got {fd'.postconditions.size}"
  expect (fd'.postconditions[0]!.softBEq
            (.intGe (.var "result" .none) (.intLit 0 .none) .none))
    "round-trip corrupted verified postcondition formula"
  expect (fd'.admittedPostconditions.size == 1)
    s!"round-trip dropped admitted postconditions: got {fd'.admittedPostconditions.size}"
  expect (fd'.admittedPostconditions[0]!.softBEq
            (.intGe (.var "result" .none) (.old (.var "x" .none) .none) .none))
    "round-trip corrupted admitted postcondition formula (old wrapping must survive)"
  expect (fd'.raisedPostconditions.size == 1)
    s!"round-trip dropped raised postconditions: got {fd'.raisedPostconditions.size}"
  expect (fd'.raisedPostconditions[0]!.softBEq
            (.intGe (.var "exc" .none) (.old (.var "x" .none) .none) .none))
    "round-trip corrupted raised postcondition formula"
  expect (fd'.modifies.size == 1) s!"round-trip dropped modifies: got {fd'.modifies.size}"
  expect (fd'.modifies[0]!.softBEq (.var "self_x" .none)) "round-trip corrupted modifies target"
  expect (fd'.ghosts.size == 1) s!"round-trip dropped ghosts: got {fd'.ghosts.size}"
  expect (fd'.ghosts[0]!.name == "g") "round-trip corrupted ghost name"
  expect fd'.ghosts[0]!.type.isSome "round-trip dropped ghost type="
  let some ginit := fd'.ghosts[0]!.init
    | throw <| IO.userError "round-trip dropped ghost init="
  expect (ginit.softBEq (.intLit 7 .none)) "round-trip corrupted ghost init expression"
  let cd : Specs.ClassDef := {
    loc := .none
    name := "C"
    methods := #[fd]
    invariants := #[{ source := "lambda self: inv", binder := "self", formula := some (.var "inv" .none) },
      { source := "lambda s: s.f()", binder := "s", formula := none }]
  }
  let cd' ← match DDM.ClassDecl.fromDDM (ClassDef.toDDMDecl cd) with
    | .ok r => pure r
    | .error (_, msg) => throw <| IO.userError s!"ClassDecl.fromDDM failed: {msg}"
  expect (cd'.invariants.size == 2) s!"round-trip dropped invariants: got {cd'.invariants.size}"
  expect ((cd'.invariants[0]!.formula.map (·.softBEq (.var "inv" .none))).getD false
      && cd'.invariants[0]!.source == "lambda self: inv" && cd'.invariants[0]!.binder == "self")
    "round-trip corrupted the translated invariant"
  expect (cd'.invariants[1]!.formula.isNone && cd'.invariants[1]!.source == "lambda s: s.f()"
      && cd'.invariants[1]!.binder == "s")
    "round-trip corrupted the untranslated invariant"
  expect (cd'.methods.size == 1) s!"round-trip dropped class method: got {cd'.methods.size}"
  expect (cd'.methods[0]!.admittedPostconditions.size == 1
          && cd'.methods[0]!.modifies.size == 1
          && cd'.methods[0]!.ghosts.size == 1)
    "round-trip dropped a class method's admitted/modifies/ghost fields"

#guard_msgs in
#eval serdeRoundTripTest

/-! ## Module-scope ghost declarations -/

meta def findModuleGhost (sigs : Array Signature) (name : String) : IO Specs.Ghost := do
  let some g := sigs.findSome?
      (fun | .ghostDecl g => if g.name == name then some g else none | _ => none)
    | throw <| IO.userError s!"module ghost `{name}` not found"
  return g

-- Explicit `init=` is retained; an omitted one stays nondeterministic.
#guard_msgs in
#eval runNativeCase "module_ghost_decl" fun sigs _ => do
  let counter ← findModuleGhost sigs "counter"
  let some tp := counter.type
    | throw <| IO.userError "module ghost 'counter' lost its declared type"
  expect (compare tp (SpecType.ident .none .builtinsInt) == .eq)
    "module ghost 'counter' type did not resolve to `int`"
  let some init := counter.init
    | throw <| IO.userError "module ghost 'counter' lost its initializer"
  expect (init.softBEq (.intLit 0 .none)) "initializer of 'counter' did not match `0`"
  let flag ← findModuleGhost sigs "flag"
  expect flag.init.isNone "module ghost 'flag' gained an initializer"
  let _ ← findFn sigs "read_counter"
  pure ()

-- A contract's ghost reference survives translation.
#guard_msgs in
#eval runNativeCase "module_ghost_ref" fun sigs _ => do
  let f ← findFn sigs "read_counter"
  expect (f.admittedPostconditions.size == 1)
    s!"contract referencing a module ghost was dropped: got \
       {f.admittedPostconditions.size} admitted postconditions"
  expect (f.admittedPostconditions[0]!.softBEq
      (.intGe (.var "result" .none) (.var "counter" .none) .none))
    "admitted postcondition did not match `result >= counter`"

-- A contract may reference a ghost declared later in the file.
#guard_msgs in
#eval runNativeCase "module_ghost_forward_ref" fun sigs _ => do
  let _ ← findModuleGhost sigs "later"
  let f ← findFn sigs "read_later"
  expect (f.admittedPostconditions.size == 1)
    s!"forward reference to a module ghost was dropped: got \
       {f.admittedPostconditions.size} admitted postconditions"
  expect (f.admittedPostconditions[0]!.softBEq
      (.intGe (.var "result" .none) (.var "later" .none) .none))
    "admitted postcondition did not match `result >= later`"

-- A parameter shadows a module ghost of the same name inside that procedure.
#guard_msgs in
#eval runNativeCase "module_ghost_shadowed" fun sigs _ => do
  let _ ← findModuleGhost sigs "counter"
  let f ← findFn sigs "takes_counter"
  expect (f.preconditions.size == 1)
    s!"expected 1 precondition, got {f.preconditions.size}"
  expect (f.preconditions[0]!.formula.softBEq
      (.intGe (.var "counter" .none) (.intLit 0 .none) .none))
    "precondition did not match `counter >= 0`"

-- A module ghost survives the DDM serialization round-trip.
#guard_msgs in
#eval runNativeCase "module_ghost_decl" fun sigs _ => do
  let counter ← findModuleGhost sigs "counter"
  let cmd := Signature.toDDM (.ghostDecl counter)
  let back ← match DDM.Command.fromDDM cmd with
    | .ok r => pure r
    | .error (_, msg) => throw <| IO.userError s!"Command.fromDDM failed: {msg}"
  let some counter' := (fun | .ghostDecl g => some g | _ => none) back
    | throw <| IO.userError "round-trip did not yield a ghostDecl"
  expect (counter'.name == "counter") s!"round-trip corrupted ghost name: {counter'.name}"
  let some tp := counter.type
    | throw <| IO.userError "source ghost 'counter' has no type to round-trip"
  let some tp' := counter'.type
    | throw <| IO.userError "round-trip dropped the ghost type"
  expect (compare tp' tp == .eq) "round-trip corrupted the ghost type"
  let some init' := counter'.init
    | throw <| IO.userError "round-trip dropped the ghost initializer"
  expect (init'.softBEq (.intLit 0 .none)) "round-trip corrupted the ghost initializer"

-- A repeated ghost name is a duplicate in the module-wide namespace.
#guard_msgs in
#eval expectNativeCaseError "module_ghost_dup" "duplicate"

-- A ghost's `type=` resolves a module-local alias declared before it.
#guard_msgs in
#eval runNativeCase "module_ghost_type_alias" fun sigs _ => do
  let counter ← findModuleGhost sigs "counter"
  let some tp := counter.type
    | throw <| IO.userError "module ghost 'counter' lost its aliased type"
  expect (compare tp (SpecType.ident .none .builtinsInt) == .eq)
    "aliased ghost type did not resolve to `int`"
  let some init := counter.init
    | throw <| IO.userError "module ghost 'counter' lost its initializer"
  expect (init.softBEq (.intLit 0 .none)) "initializer of 'counter' did not match `0`"

-- A ghost's `type=` resolves a TypedDict alias declared before it.
#guard_msgs in
#eval runNativeCase "module_ghost_typeddict_alias" fun sigs _ => do
  let pending ← findModuleGhost sigs "pending"
  let some tp := pending.type
    | throw <| IO.userError "module ghost 'pending' lost its TypedDict type"
  let expected := SpecType.typedDict .none #["k"] #[SpecType.ident .none .builtinsStr] #[true]
  expect (compare tp expected == .eq)
    "ghost type did not resolve to the TypedDict alias `Item`"

-- A ghost's `type=` resolves a user-declared class defined before it.
#guard_msgs in
#eval runNativeCase "module_ghost_class_ref" fun sigs _ => do
  let pending ← findModuleGhost sigs "pending"
  let some tp := pending.type
    | throw <| IO.userError "module ghost 'pending' lost its class type"
  let item : PythonIdent :=
    { pythonModule := ModuleName.ofString! "native_cases.module_ghost_class_ref"
      name := "Item" }
  expect (compare tp (SpecType.ident .none item) == .eq)
    "ghost type did not resolve to the user-declared class `Item`"

-- A ghost's `type=` sees only bindings declared before it (source order).
#guard_msgs in
#eval expectNativeCaseError "module_ghost_alias_after_ghost" "Unknown identifier MyInt"

-- A name that a typing import binds is bound by an assignment too, so the model is rejected.
#guard_msgs in
#eval expectNativeCaseError "module_ghost_import_shadows_alias" "'MyType' has another binding than its typing import"

-- A from-import of a model module rebinds an earlier assignment before the ghost reads it.
#guard_msgs in
#eval runNativeCase "module_ghost_from_import_shadows_alias" fun sigs _ => do
  let g ← findModuleGhost sigs "g"
  let some tp := g.type
    | throw <| IO.userError "module ghost 'g' lost its type"
  expect (toString tp == "import_test.service.module.ServiceClass") s!"ghost type: {tp}"

-- A rebind after the ghost does not change the binding the ghost resolved.
#guard_msgs in
#eval runNativeCase "module_ghost_rebind_after_ghost" fun sigs _ => do
  let counter ← findModuleGhost sigs "counter"
  let some tp := counter.type
    | throw <| IO.userError "module ghost 'counter' lost its type"
  expect (compare tp (SpecType.ident .none .builtinsInt) == .eq)
    "ghost type did not keep the binding from before the rebind"

-- Ghost scoping does not broaden module resolution: a forward alias reference
-- still errors.
#guard_msgs in
#eval expectNativeCaseError "forward_alias_rejected" "Unknown identifier LATER"

-- The main loop must not see pre-scanned import bindings early.
#guard_msgs in
#eval expectNativeCaseError "forward_import_rejected" "Unknown identifier MyAlias"

-- Import-created extern signatures keep their source position: the extern
-- rebinding of `T` must come after the class it shadows.
#guard_msgs in
#eval runNativeCase "extern_import_after_class" fun sigs _ => do
  let classIdx := sigs.findIdx? fun | .classDef d => d.name == "T" | _ => false
  let externIdx := sigs.findIdx? fun | .externTypeDecl n _ => n == "T" | _ => false
  let some c := classIdx | throw <| IO.userError "classDef T not found"
  let some e := externIdx | throw <| IO.userError "externTypeDecl T not found"
  unless c < e do
    throw <| IO.userError s!"extern T at {e} precedes classDef T at {c}"

-- Ghost scoping does not broaden module resolution: a forward class base
-- still errors.
#guard_msgs in
#eval expectNativeCaseError "forward_class_base_rejected" "Unknown base class 'B'"

-- A binding of `ghost` is rejected, and the `ghost(...)` after it is an ordinary call, which is
-- rejected too.
#guard_msgs in
#eval expectNativeCaseErrorsAt "ghost_name_shadowed" #[(2, "the model binds 'ghost'"), (3, "an expression statement at module level")]

-- The same holds for a binding by a def.
#guard_msgs in
#eval expectNativeCaseErrorsAt "ghost_name_shadowed_def" #[(2, "the model binds 'ghost'"), (6, "an expression statement at module level")]

-- The same holds for a binding by an import alias.
#guard_msgs in
#eval expectNativeCaseErrorsAt "ghost_name_shadowed_import" #[(2, "the model binds 'ghost'"), (4, "an expression statement at module level")]

-- An expression statement at module level or in a class body may change what the model
-- means, so it is an error; a constant, such as a docstring or `...`, is allowed.
#guard_msgs in
#eval expectNativeCaseError "module_expr_setattr" "an expression statement at module level is not supported"

#guard_msgs in
#eval expectNativeCaseError "module_expr_raises" "an expression statement at module level is not supported"

#guard_msgs in
#eval expectNativeCaseError "class_expr_call" "an expression statement in the class body of C is not supported"

#guard_msgs in
#eval expectNativeCaseErrorsAt "class_field_value"
  #[(6, "the value of the field x of C is not supported"),
    (7, "the value of the field y of C is not supported")]

-- An int, bool, float or None literal is kept as the field's value.
#guard_msgs in
#eval runNativeCase "class_field_literals" fun sigs warnings => do
  let some c := sigs.findSome? (fun | .classDef c => some c | _ => none)
    | throw <| IO.userError "class C not found"
  let values := c.fields.map fun f => (f.name, match f.value with
    | some (.intLit i _) => s!"int {i}"
    | some (.floatLit v _) => s!"float {v}"
    | some (.boolLit b _) => s!"bool {b}"
    | some (.noneLit _) => "None"
    | some _ => "other"
    | none => "none")
  expect (values == #[("a", "int -1"), ("b", "float -2.5"), ("c", "bool true"), ("d", "None"),
      ("e", "none")]) s!"values: {values}"
  expect warnings.isEmpty s!"warnings: {warnings}"

-- An assignment's value runs when the model is imported, so its `|` must evaluate under
-- CPython; an annotation is read as a stub type.
#guard_msgs in
#eval expectNativeCaseErrorsAt "union_string_value" #[(1, "this | raises a TypeError")]

#guard_msgs in
#eval expectNativeCaseErrorsAt "union_none_value" #[(1, "this | raises a TypeError")]

#guard_msgs in
#eval runNativeCase "union_value_allowed" fun sigs warnings => do
  let f ← findFn sigs "f"
  let types := f.args.args.map (toString ·.type)
  expect (types == #["Union[_types.NoneType, builtins.int]",
      "Union[_types.NoneType, typing.List[builtins.int]]"])
    s!"types: {types}"
  expect warnings.isEmpty s!"warnings: {warnings}"

#guard_msgs in
#eval runNativeCase "stub_self_reference" fun sigs warnings => do
  let some c := sigs.findSome? (fun | .classDef c => some c | _ => none)
    | throw <| IO.userError "class C not found"
  let some m := c.methods.find? (·.name == "m")
    | throw <| IO.userError "method m not found"
  let types := (m.args.args.map (toString ·.type)).push (toString m.returnType)
  expect (types == #["native_cases.stub_self_reference.C", "native_cases.stub_self_reference.C",
      "native_cases.stub_self_reference.C"]) s!"types: {types}"
  expect warnings.isEmpty s!"warnings: {warnings}"

-- PySpec reads `requires`, `ghost` and its other forms by name, so a model can't bind them.
#guard_msgs in
#eval expectNativeCaseErrorsAt "module_binds_requires" #[(7, "the model binds 'requires'")]

#guard_msgs in
#eval expectNativeCaseErrorsAt "class_binds_ensures" #[(2, "the class body of C binds 'ensures'")]

#guard_msgs in
#eval expectNativeCaseErrorsAt "binds_exception" #[(2, "the model binds 'Exception'")]

-- CPython renames a private name of a class body, and PySpec reads names as written.
#guard_msgs in
#eval expectNativeCaseErrorsAt "private_names" #[
  (7, "the class body of C uses the private name '__f', which CPython renames to '_C__f'"),
  (8, "the class body of C uses the private name '__T'"),
  (9, "the class body of C uses the private name '__Inner'"),
  (11, "the class body of C uses the private name '__m'"),
  (13, "the class body of C uses the private name '__a'"),
  (13, "the class body of C uses the private name '__kw'"),
  (15, "the class body of C uses the private name '__T'"),
  (17, "the class body of C uses the private name '__y'"),
  (21, "the class body of C uses the private name '__g'"),
  (23, "the class body of C uses the private name '__z'"),
  (24, "the class body of C uses the private name '__c'"),
  (26, "the class body of C uses the private name '__i'"),
  (27, "the class body of C uses the private name '__i'")]

#guard_msgs in
#eval expectNativeCaseErrorsAt "private_nested_base" #[
  (5, "the class body of O uses the private name '__B', which CPython renames to '_O__B'")]

-- A `**` mapping and a lambda's default values run when the module is imported, but PySpec
-- doesn't read them.
#guard_msgs in
#eval expectNativeCaseErrorsAt "unread_arguments" #[
  (4, "a ** argument in ghost(...) runs when the module is imported, and PySpec doesn't read it"),
  (6, "a ** argument in requires(...)"),
  (10, "a default value of a lambda parameter in requires(...)"),
  (14, "a default value of a lambda parameter in requires(...)"),
  (18, "a ** argument in invariant(...)"),
  (22, "an argument other than a lambda or a constant in admit(...)"),
  (26, "a default value of a lambda parameter in requires(...)"),
  (30, "this | raises a TypeError when CPython evaluates it"),
  (32, "this | raises a TypeError when CPython evaluates it")]

-- CPython evaluates the init= of a function's ghost when it imports the model, but PySpec reads
-- it when the function is called, so an init= other than a constant is recorded as dropped.
#guard_msgs in
#eval runNativeCase "ghost_init_runs" fun sigs _ => do
  let got ← #["f", "literal", "negative", "negated_none"].mapM fun n => do
    return (← findFn sigs n).dropped.map fun c => (c.kind.tag, c.source)
  expect (got == #[#[("ghost init=", "len(\"ab\")")], #[], #[], #[("ghost init=", "-None")]])
    s!"dropped: {got}"

-- CPython evaluates a class body's annotations, defaults, decorators and bases in the class
-- body, where they read the names that the body bound before them.
#guard_msgs in
#eval expectNativeCaseErrorsAt "class_body_bindings" #[
  (15, "the class body of C reads 'K', which it binds itself; PySpec reads the module's 'K' instead"),
  (18, "the class body of C reads 'K'"),
  (21, "the class body of C reads 'K'"),
  (24, "the class body of C reads 'K'"),
  (29, "the class body of C reads 'int'"),
  (32, "the class body of C reads 'K'"),
  (37, "the class body of C reads 'overload'")]

-- Inside its own class statement, a class's unquoted name reads the binding that the name had
-- before the statement: a builtin, a function or an import.
#guard_msgs in
#eval expectNativeCaseErrorsAt "class_own_name" #[
  (3, "the class body of TimeoutError reads 'TimeoutError', which CPython reads as the \
    'TimeoutError' bound before the class statement; write \"TimeoutError\" to name the class"),
  (10, "the class body of D reads 'D', which CPython reads as the 'D' bound before"),
  (15, "the class body of Inner reads 'Warning', which CPython reads as the 'Warning' bound before"),
  (21, "the class body of BaseClass reads 'BaseClass', which CPython reads as the 'BaseClass' bound before")]

-- An annotation that names its own class raises NameError when CPython imports the module, and
-- PySpec reads it as a stub does.
#guard_msgs in
#eval runNativeCase "own_class_annotation" fun sigs _ => do
  let c ← findClass sigs "D"
  let returns ← #["clone", "same", "int"].mapM fun n => return toString (← findMethod c n).returnType
  expect (returns == #["native_cases.own_class_annotation.D", "native_cases.own_class_annotation.D",
    "builtins.int"]) s!"returns: {returns}"
  let o ← findClass sigs "O"
  let nested ← o.subclasses.mapM fun c => do return toString (← findMethod c "f").returnType
  expect (nested == #["native_cases.own_class_annotation.I", "builtins.int"]) s!"O's classes: {nested}"
  let t ← findClass sigs "TimeoutError"
  let r := toString (← findMethod t "f").returnType
  expect (r == "native_cases.own_class_annotation.TimeoutError") s!"TimeoutError.f returns {r}"

-- CPython imports a `typing` module of the search path in place of the standard one: a module,
-- a package or a compiled module, also when only an imported model imports `typing`.
#guard_msgs in
#eval do
  let shadow := "which CPython imports in place of the standard 'typing'"
  let cases : List (String × String × Nat) := [("shadowed_typing", "model", 1),
    ("shadowed_typing", "indirect", 1), ("shadowed_typing_package", "model", 1),
    ("shadowed_typing_compiled", "model", 1)]
  for (dir, stem, line) in cases do
    let some e ← nativeCaseError stem (dir := testDir / dir) (searchPath := testDir / dir)
      (modulePrefix := "") | return
    unless e.contains shadow && (stem != "indirect" || e.contains "other.py:1:") &&
        (stem == "indirect" || e.contains s!"{stem}.py:{line}:") do
      throw <| IO.userError s!"{dir}/{stem}: {e}"

-- CPython never imports a `builtins` module of the search path, since `builtins` is built in.
#guard_msgs in
#eval runNativeCase "model" (dir := testDir / "shadowed_builtins")
    (searchPath := testDir / "shadowed_builtins") (modulePrefix := "") fun sigs _ => do
  discard <| findFn sigs "f"

-- PySpec records where each field and class variable is, in source order.
#guard_msgs in
#eval runNativeCase "body_positions" fun sigs _ => do
  let c ← findClass sigs "C"
  let a := c.fields[0]!.loc.start.byteIdx
  let k := c.classVars[0]!.loc.start.byteIdx
  let b := c.fields[1]!.loc.start.byteIdx
  expect (0 < a && a < k && k < b) s!"positions: a {a}, K {k}, b {b}"

#guard_msgs in
#eval runNativeCase "private_class_decorator" fun sigs warnings => do
  let c ← findClass sigs "C"
  expect (c.invariants.map (·.source) == #["lambda self: self.__x >= 0"])
    s!"invariants: {c.invariants.map (·.source)}"
  expect warnings.isEmpty s!"warnings: {warnings}"

#guard_msgs in
#eval runNativeCase "private_not_renamed" fun sigs warnings => do
  let f ← findFn sigs "f"
  expect (f.args.args.map (toString ·.type) == #["builtins.int"]) "f's parameter type"
  expect warnings.isEmpty s!"warnings: {warnings}"

#guard_msgs in
#eval runNativeCase "docstrings_allowed" fun sigs warnings => do
  let names := sigs.filterMap fun | .classDef c => some c.name | _ => none
  expect (names == #["C"]) s!"classes: {names}"
  expect warnings.isEmpty s!"warnings: {warnings}"

-- The same holds for a binding by a tuple assignment, whose target is also unsupported.
#guard_msgs in
#eval expectNativeCaseErrorsAt "ghost_name_shadowed_tuple" #[(2, "Unsupported target"), (2, "the model binds 'ghost'"), (3, "an expression statement at module level")]

-- The same holds for a binding by a walrus statement.
#guard_msgs in
#eval expectNativeCaseErrorsAt "ghost_name_shadowed_walrus" #[(2, "the model binds 'ghost'"), (3, "an expression statement at module level")]

-- The same holds for a walrus nested inside another expression.
#guard_msgs in
#eval expectNativeCaseErrorsAt "ghost_name_shadowed_walrus_nested" #[(2, "the model binds 'ghost'"), (3, "an expression statement at module level")]

-- A walrus rebinding a type alias drops the stale binding: the later ghost
-- `type=` use is rejected instead of resolving to the pre-rebind value.
#guard_msgs in
#eval expectNativeCaseError "module_ghost_walrus_rebind_alias" "Unknown identifier MyInt"

-- A def rebinding a type alias drops the stale binding likewise.
#guard_msgs in
#eval expectNativeCaseError "module_ghost_def_shadows_alias" "Unknown identifier MyInt"

-- A tuple assignment rebinding a type alias drops the stale binding likewise
-- (the tuple target itself is also a fatal error in the main loop).
#guard_msgs in
#eval expectNativeCaseError "module_ghost_tuple_rebind_alias" "Unknown identifier MyInt"

-- A dotted un-aliased import binds its top-level name, so a scratch class of
-- that name drops its stale binding for later ghost types.
#guard_msgs in
#eval expectNativeCaseError "module_ghost_dotted_import_shadows_class"
  "Unknown identifier import_test"

/-! ## Required members of a TypedDict

PySpec reads which members of a TypedDict are required as CPython 3.12's `__required_keys__` does
(PEP 655): a member written `Required[T]` is required, one written `NotRequired[T]` is not, and any
other member is required when `total=` is `True`, its default. Each case below is checked against
a fixed table and against CPython's own `__required_keys__` and `__optional_keys__`. -/

/-- The required and the optional members of each TypedDict alias in `sigs`, by alias name,
sorted. -/
meta def membersOfAliases (sigs : Array Signature) : Array (String × Array String × Array String) :=
  sigs.filterMap fun
    | .typeDef d => (d.definition.asTypedDict).map fun fields =>
        (d.name, ((fields.filter (·.required)).map (·.name)).qsort (· < ·),
          ((fields.filter (!·.required)).map (·.name)).qsort (· < ·))
    | _ => none

/-- CPython's `__required_keys__` and `__optional_keys__` of each TypedDict of `file`, by name,
sorted. -/
meta def cpythonMembers (pythonCmd : System.FilePath) (file : System.FilePath) :
    IO (Array (String × Array String × Array String)) := do
  let script := "import importlib.util, sys\n\
    spec = importlib.util.spec_from_file_location('fixture', sys.argv[1])\n\
    m = importlib.util.module_from_spec(spec)\n\
    spec.loader.exec_module(m)\n\
    for n, v in sorted(vars(m).items()):\n\
    \x20   if hasattr(v, '__required_keys__'):\n\
    \x20       print(n + ':' + ','.join(sorted(v.__required_keys__)) + ':' + ','.join(sorted(v.__optional_keys__)))\n"
  let out ← IO.Process.output
    { cmd := toString pythonCmd, args := #["-I", "-B", "-c", script, file.toString] }
  unless out.exitCode == 0 do throw <| IO.userError s!"CPython failed on {file}: {out.stderr}"
  let keys (ks : String) : Array String := ((ks.splitOn ",").filter (!·.isEmpty)).toArray
  ((out.stdout.splitOn "\n").filter (!·.isEmpty)).toArray.mapM fun line =>
    match line.splitOn ":" with
    | [n, req, opt] => pure (n, keys req, keys opt)
    | _ => throw <| IO.userError s!"unexpected line from CPython: {line}"

#guard_msgs in
#eval runNativeCase "typeddict_total" fun sigs warnings => do
  -- `Opt = NotRequired[int]` is not a type alias; the member that names it reads the wrapper.
  expect (warnings.size == 1 && warnings.all (·.contains "skipped non-type Assign (Opt)"))
    s!"expected one warning on Opt, got {warnings}"
  let got := (membersOfAliases sigs).qsort (·.1 < ·.1)
  let expected : Array (String × Array String × Array String) := #[
    ("Named", #["bare"], #["opt"]),
    ("Plain", #["bare", "req"], #["opt"]),
    ("TotalFalse", #["req"], #["bare", "opt"]),
    ("TotalTrue", #["bare", "req"], #["opt", "quoted"])]
  expect (got == expected) s!"members: {got}"
  withPython fun pythonCmd => do
    let cpython ← cpythonMembers pythonCmd (testDir / "native_cases" / "typeddict_total.py")
    expect (got == cpython) s!"PySpec reads {got}, CPython {cpython}"

-- The fixtures of return schemas (`docs/PythonToDyn.md` §12.3, *Return schema*) read their
-- members as CPython does, so their presence clauses state what CPython's TypedDicts say.
#guard_msgs in
#eval for stem in ["return_schema", "return_schema_overload", "return_schema_aws"] do
  runNativeCase stem (dir := testDir / "dyn_cases") (searchPath := testDir / "dyn_cases")
      (modulePrefix := "") fun sigs _ => do
    let got := (membersOfAliases sigs).qsort (·.1 < ·.1)
    expect (!got.isEmpty) s!"{stem}: no TypedDicts"
    withPython fun pythonCmd => do
      let cpython ← cpythonMembers pythonCmd (testDir / "dyn_cases" / s!"{stem}.py")
      expect (got == cpython) s!"{stem}: PySpec reads {got}, CPython {cpython}"

-- A wrapper inside another type, or around a parameter, is rejected, as PEP 655 requires of type
-- checkers. CPython 3.12 reads line 3's member as not required, since a Union of two equal types
-- collapses to NotRequired[int].
#guard_msgs in
#eval expectNativeCaseErrorsAt "typeddict_nested_wrapper" <|
  #[3, 4, 5, 6, 7, 8, 9, 11].map fun l =>
    (l, "Required[...] and NotRequired[...] may only be the whole type of a TypedDict member")

-- A key that the dict gives twice rejects the model: CPython keeps the last one, and two
-- readings of one key would make a contract state the wrong one.
#guard_msgs in
#eval expectNativeCaseError "typeddict_duplicate_key" "TypedDict 'Out' gives the key 'a' twice"

-- `Annotated` around a wrapper is rejected (CPython reads `b` as optional).
#guard_msgs in
#eval expectNativeCaseError "typeddict_annotated_wrapper" "Annotated is not defined in module typing"

-- A wrapper inside a string is rejected: PySpec reads the string as a class name. CPython reads
-- `b` as required, since it doesn't look inside the string, although the author meant it to be
-- optional.
#guard_msgs in
#eval expectNativeCaseError "typeddict_quoted_wrapper" "Class NotRequired[int] not defined"
end
