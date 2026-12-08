/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Proto.Iter

set_option autoImplicit false

/-!
# Calls

Generic over the record of primitives, the lowering of call arguments: `mkKwargs` and
`argsTupleStep` (`f(*it)`); `f(**m)` is `Mapping.lean`'s, and `print` is `Repr.lean`'s.  The
binding of a call's arguments to a translated function's parameters is `bindArgs`, and
`bindArgsWithDefaults` for a function with defaults; both run `bindArgsWith`.

The calls themselves are `callN`'s (`Lookup.lean`).  A `TypeError` of `argsTuple` or `dictMerge`
whose message names a function object (CPython's `__main__.g()`) stops with a gap, since the
model doesn't hold a function's `__qualname__`.
-/

namespace StrataPython.Dyn.Sem.Proto

@[expose] public section

section
variable {m : Type → Type 1} {V : Type}

/-- `str(v)` for a value whose `str` runs no protocol: a `str`, an `int`, a `bool`, a `float` or
`None`; `none` for any other value. -/
def plainStr? [PyCalls m V] (v : V) : m (Option String) := do
  match ← PyPure.immView v with
  | some (.str s) => pure (some s.s)
  | some (.bool b) => pure (some (if b then "True" else "False"))
  | some .none => pure (some "None")
  | some (.float f) => pure (some (Format.floatRepr f))
  | some (.int i) => match Format.intRepr i with
    | .ok s => pure (some s)
    | .error f => ofFailure f
  | _ => pure none

/-- The description of the callee `f` in a `TypeError` about its arguments, as CPython's
`_PyObject_FunctionStr` gives it: `print()`, or `module.Q()` for a built-in function or type of
another module.  A function object and any other callee stop with a gap: the message needs their
`__qualname__` or their `str`. -/
def calleeName [PyCalls m V] (f : V) : m String := do
  match ← PyPure.immView f with
  | some (.builtin b) =>
    if b.info.kind == .other then PyPure.gap "a TypeError that names this built-in is not modelled yet"
    let pre := if b.info.module == "builtins" then "" else s!"{b.info.module}."
    pure s!"{pre}{b.info.qualname}()"
  | _ => PyPure.gap "a TypeError that names a function is not modelled yet"

/-- `tuple(it)` for `f(*it)`: CPython's `CALL_FUNCTION_EX`, for a built-in sequence or a dict;
`TypeError` naming `f` for a value that is not iterable. -/
def argsTuple [PyCalls m V] (f it : V) : m V := do
  if let some (.tuple _) ← PyPure.immView it then return it
  userCheck it it
  if (← seqOf it).isSome || (← isDict it) || (← anySet? it).isSome then
    return PyPure.imm (m := m) (.tuple (← (← iterSeq it fun _ => "").items))
  if (← PyPure.immView it).isSome then
    raiseBuiltin "TypeError"
      s!"{← calleeName f} argument after * must be an iterable, not {← typeName it}"
  PyPure.gap "a * argument of this built-in type is not modelled yet"

/-- **`tuple(it)` for `f(*it)`, as CPython's `CALL_FUNCTION_EX`**, one activation of it: a tuple as
it is, an exact built-in container at once; otherwise `TypeError` naming `f` for a value with
neither `__iter__` nor `__getitem__`, else `iter(it)` after its length hint, the items gathered in
a list, its iterator the state. -/
def argsTupleStep [PyWrites m V] [PyNew m V] (f it : V) (st : Option (V × V)) :
    m (LoopStep (V × V) V) := do
  let (lst, iter) ← match st with
    | some x => pure x
    | none =>
      if let some (.tuple _) ← PyPure.immView it then return .done it
      if ← exactBuiltinIterable it then return .done (← argsTuple f it)
      let t ← PyReads.classOf it
      if (← lookupType t "__iter__").isNone && (← lookupType t "__getitem__").isNone then
        raiseBuiltin "TypeError"
          s!"{← calleeName f} argument after * must be an iterable, not {← typeName it}"
      let i ← getIter it
      hintCheck (← lengthHint it 10)
      pure (← PyPure.allocList #[], i)
  match ← forEachItem iterNext iter () fun x _ => do
      PyWrites.listAppend lst x
      pure (.next ()) with
  | .more _ => return .more (lst, iter)
  | .done _ =>
    let some xs ← listOf? lst | PyPure.gap "argsTuple: the list of the items is not a list"
    return .done (PyPure.imm (m := m) (.tuple xs))

/-- A gap unless `builtins.__import__` is the built-in one: CPython's `IMPORT_NAME` calls it
whenever it has been replaced. -/
def importCheck [PyCalls m V] : m Unit := do
  match ← PyReads.builtinGet "__import__" with
  | some v =>
    if !((← PyPure.immView v) matches some (.builtin .«__import__»)) then
      PyPure.gap "an import after builtins.__import__ was replaced is not modelled yet"
  | none => PyPure.gap "an import after builtins.__import__ was deleted is not modelled yet"

/-- `module.name` for the `builtins` module, which the translator uses for names that are not in
the source; a missing name, or any other module, stops with a gap. -/
def qualifiedRef [PyCalls m V] (module name : String) : m V := do
  if module != "builtins" then PyPure.gap s!"a reference into module {module} is not modelled yet"
  let some v ← PyReads.builtinGet name | PyPure.gap s!"builtins.{name} is missing"
  pure v

/-- The frames of this piece's own step: `type.__call__` while the `__new__` that it called
(`typeNew`, with the call's class and arguments) or the `__init__` (`typeInit`, with the object
that `__new__` made) is a suspended machine, and an instance's `__call__` (`callLevel`). -/
inductive OpsLoopState (V : Type) where
  | typeNew (cls args kwargs : V)
  | typeInit (obj : V)
  /-- An instance's `__call__`, run one C level deeper (`_PyObject_MakeTpCall`), whose machine
  suspended. -/
  | callLevel

section
variable {S : Type} [PyWrites m V] [PyMachines m V S] [HasLoopPart S (OpsLoopState V)]

/-- A call of `f` that a step machine may suspend: its machine's first step, or else `callN`. A
model module's attribute, which a descriptor's `__get__` may give, calls its adapter. -/
def stepCall (f args kwargs : V) : m (CallStep S V) := do
  let f := (PyPure.modelCallee (m := m) f).getD f
  match ← PyMachines.startStep f args kwargs with
  | some r => pure r
  | none => .done <$> callN dispatchDepth f args kwargs

/-- **The first step of a step machine for the `tp_new` of the built-in type `t`**, bound to
`self`, as a class call starts it (`callTpNew`).  The `.tpNew` value that names it is made here and
handed to `startStep` at once; a piece's machine reads it to choose itself and keeps no callee: this
call is the value's whole life. -/
def startTpNew (self : V) (t : Builtin) (args kwargs : V) : m (Option (CallStep S V)) :=
  PyMachines.startStep (PyPure.imm (m := m) (.bound self t "__new__" .tpNew)) args kwargs

/-- Stops with a gap when a program's `str(x)` would run the program's `__init__` (`init`, of the
class `t`) on `obj`, an instance of a subclass of `str` (a `__str__` may return one): `cls` is
`str`, called with one argument by position and no keyword. CPython 3.12 runs that `__init__` on
a call site's first runs but not once the site is specialised (`CALL_NO_KW_STR_1`), so the
outcome is not a function of the program; a built-in's call (`callN`) always runs it, as
`type_call` does. -/
def strInitGap (cls obj args kwargs init t : V) : m Unit := do
  if !((← PyPure.immView cls) matches some (.builtin .str)) then return
  let some (.tuple xs) ← PyPure.immView args | return
  if xs.size != 1 || (← PyReads.dictLen kwargs) != 0 then return
  if (← PyPure.immView obj).isSome || (← isOwnSlot "__init__" init t) then return
  PyPure.gap "whether str(x) runs __init__ on a result that is an instance of a subclass of str \
    depends on CPython's call specialisation"

/-- `typeInitStep`'s call of `__init__` on `obj`, the result of a call of `cls`: the entry `init`
bound to `obj` and its class `t`, then called on the call's arguments, which may suspend as a
`typeInit` frame; `TypeError` unless it returns `None`; then `obj`. `strInitGap` stops first. -/
def initStepCall (cls obj args kwargs init t : V) : m (CallStep S V) := do
  strInitGap cls obj args kwargs init t
  let initF ← descrGetN dispatchDepth init (some obj) t
  match ← stepCall initF args kwargs with
  | .suspend fs => return .suspend (HasLoopPart.inj (OpsLoopState.typeInit obj) :: fs)
  | .done r =>
    if !((← PyPure.immView r) matches some .none) then
      raiseBuiltin "TypeError" s!"__init__() should return None, not '{← typeName r}'"
    return .done obj

/-- `type.__call__` after `__new__` made `obj`: `__init__` when `obj` is an instance of `cls`,
which may suspend as a `typeInit` frame; then `obj`. -/
def typeInitStepSlow (cls obj args kwargs : V) : m (CallStep S V) :=
  initPart (initStepCall cls obj args kwargs) (.done obj) cls obj

/-- `typeInitStepSlow` with the lookups on built-in types taken from `ip`, the `__init__` part of
a plan (`PyCalls.typePlan?`): `initPartFast`.  At the rule monad it is `typeInitStepSlow`
(`typeInitStepFast_eq`, `TypePlanCorrect.lean`). -/
def typeInitStepFast (ip : Builtin → InitPlan V) (cls obj args kwargs : V) : m (CallStep S V) :=
  initPartFast ip (initStepCall cls obj args kwargs) (.done obj) cls obj

/-- **`type.__call__` after `__new__` made `obj`**: `typeInitStepSlow`, or `typeInitStepFast` when
the instance knows the call of `cls` (`PyCalls.typePlan?`). -/
def typeInitStep (cls obj args kwargs : V) : m (CallStep S V) :=
  match PyCalls.typePlan? (m := m) cls with
  | some p => typeInitStepFast p.2 cls obj args kwargs
  | none => typeInitStepSlow cls obj args kwargs

/-- **A call of the class `cls` that a step machine may suspend**: the steps of `typeCallN`, where
the `__new__` or the `__init__` that it calls may be a machine, which suspends as a `typeNew` or a
`typeInit` frame. A metaclass's own `__call__`, and the calls of `type` and `super`, whose direct
calls check their arguments first, go through `typeCallN`. -/
def typeCallStepSlow (cls args kwargs : V) : m (CallStep S V) := do
  cTypeNewGap cls
  if (← PyPure.immView cls) matches some (.builtin .type) | some (.builtin .super) then
    return .done (← typeCallN dispatchDepth true cls args kwargs)
  if (← metaCall? cls).isSome then
    return .done (← typeCallN dispatchDepth true cls args kwargs)
  PyReads.withDepth 1 do
    let some new ← lookupType cls "__new__" | PyPure.gap s!"a class without __new__"
    metaGetattributeCheck cls
    let some tpNew ← tpNewFor cls new | PyPure.gap tpNewMismatchGap
    let args' ← prepend cls args
    let step ← match tpNew with
      -- `type_call` calls the type's `tp_new` directly, without `tp_new_wrapper`'s check.
      | .builtin s u => do
        match ← startTpNew s u args' kwargs with
        | some r => pure r
        | none => .done <$> callTpNew s u args' kwargs
      | .slot => stepCall (← descrGetN dispatchDepth new none cls) args' kwargs
    match step with
    | .suspend fs =>
      return .suspend (HasLoopPart.inj (OpsLoopState.typeNew cls args kwargs) :: fs)
    | .done obj => typeInitStep cls obj args kwargs

/-- **`typeCallStepSlow` for a class whose call the instance knows** (`PyCalls.typePlan?`): `p`
gives what the call runs for `__new__` and for `__init__`.  It makes the same requests in the same
order, and takes from `p` the pure work between them.  At the rule monad it is `typeCallStepSlow`
(`typeCallStepFast_eq`, `TypePlanCorrect.lean`). -/
def typeCallStepFast (p : NewPlan × (Builtin → InitPlan V)) (cls args kwargs : V) :
    m (CallStep S V) :=
  PyReads.withDepth 1 do
    match p.1 with
    | .gap msg => PyPure.gap msg
    | .builtin u =>
      let s := PyPure.imm (m := m) (.builtin u)
      let args' ← prepend cls args
      let step : CallStep S V ← match ← startTpNew s u args' kwargs with
        | some r => pure r
        | none => .done <$> callTpNew s u args' kwargs
      match step with
      | .suspend fs =>
        return .suspend (HasLoopPart.inj (OpsLoopState.typeNew cls args kwargs) :: fs)
      | .done obj => typeInitStepFast p.2 cls obj args kwargs

/-- **A call of the class `cls` that a step machine may suspend**: `typeCallStepSlow`, or
`typeCallStepFast` when the instance knows the call (`PyCalls.typePlan?`). -/
def typeCallStep (cls args kwargs : V) : m (CallStep S V) :=
  match PyCalls.typePlan? (m := m) cls with
  | some p => typeCallStepFast p cls args kwargs
  | none => typeCallStepSlow cls args kwargs

/-- **`callResumable f args kwargs saved`**: with no saved frames, a call of `f` as `callN` makes
it, where a built-in step machine that the dispatch reaches (directly, through a class's
`__new__` or `__init__`, a bound method, an instance's `__call__` or a model module's attribute's
adapter) runs one step and gives its frames; with saved frames, the machine that the first one
names resumes, with no dispatch.
-/
def callResumable : Nat → V → V → V → List S → m (CallStep S V)
  | _, _, _, _, s :: rest => PyMachines.resume s rest
  | 0, _, _, _, [] => PyPure.gap "a call dispatch nested deeper than the model follows"
  | n + 1, f, args, kwargs, [] => do
    if let some g := PyPure.modelCallee (m := m) f then return ← callResumable n g args kwargs []
    kwargsKeysGap f kwargs
    if let some r ← PyMachines.startStep f args kwargs then return r
    match ← PyPure.immView f with
    | some (.method fn self) => callResumable n fn (← prepend self args) kwargs []
    | some (.builtin b) =>
      if b.info.kind == .type then typeCallStep f args kwargs
      else .done <$> callN dispatchDepth f args kwargs
    | some _ => .done <$> callN dispatchDepth f args kwargs
    | none =>
      match ← PyReads.objView f with
      | some (.cls _) => typeCallStep f args kwargs
      | some .inst | some (.opaque ..) =>
        let t ← PyReads.classOf f
        match ← lookupType t "__call__" with
        | some c =>
          -- `slot_tp_call` through `_PyObject_MakeTpCall` counts a C level, as `callN` counts it.
          match ← PyReads.withDepth 1 do
              callResumable n (← descrGetN dispatchDepth c (some f) t) args kwargs [] with
          | .suspend fs => return .suspend (HasLoopPart.inj (OpsLoopState.callLevel (V := V)) :: fs)
          | r => return r
        | none => .done <$> callN dispatchDepth f args kwargs
      | _ => .done <$> callN dispatchDepth f args kwargs

/-- **The resume entry of this piece's frames**, one C level deeper, as the call that suspended ran:
the inner machine resumes with the rest of the frames; a `typeNew` frame then runs `__init__` on the
object that `__new__` made, a `typeInit` frame gives the object, and a `callLevel` frame gives the
inner result. Every frame has an inner one below it: a frame list without one is a model
invariant. -/
def opsResume (fr : OpsLoopState V) (rest : List S) : m (CallStep S V) :=
  PyReads.withDepth 1 do
    let inner ← match rest with
      | s :: rest' => PyMachines.resume s rest'
      | [] => PyPure.modelInvariant "a frame list that doesn't fit the call"
    match fr, inner with
    | _, .suspend fs => return .suspend (HasLoopPart.inj fr :: fs)
    | .typeNew cls args kwargs, .done obj => typeInitStep cls obj args kwargs
    | .typeInit obj, .done r =>
      if !((← PyPure.immView r) matches some .none) then
        raiseBuiltin "TypeError" s!"__init__() should return None, not '{← typeName r}'"
      return .done obj
    | .callLevel, .done r => return .done r


/-- **One activation of `py.call`**: `callResumable` from the frames that the activation before it
saved; the frames of a suspended machine are the state of the next activation. -/
def callStep (f args kwargs : V) (st : Option (List S)) : m (LoopStep (List S) V) := do
  let saved ← match st with
    | none => pure []
    | some [] => PyPure.gap "py.call resumed with no frames"
    | some fs => pure fs
  match ← callResumable dispatchDepth f args kwargs saved with
  | .done v => return .done v
  | .suspend fs => return .more fs

end

end

section
variable {m : Type → Type 1} {V : Type}

/-- `"s"` unless `n` is 1. -/
def pluralS (n : Nat) : String := if n == 1 then "" else "s"

/-- The names `ns`, each quoted, as CPython's `format_missing` lists them: `'a'`, `'a' and 'b'`,
`'a', 'b', and 'c'`. -/
def missingList (ns : Array String) : String :=
  let q := ns.map fun n => s!"'{n}'"
  match q.size with
  | 0 => ""
  | 1 => q[0]!
  | 2 => s!"{q[0]!} and {q[1]!}"
  | k => ", ".intercalate (q.extract 0 (k - 1)).toList ++ s!", and {q[k - 1]!}"

/-- A gap if a key of the entries `kws` is exactly a `str` that names a parameter of `posOnly`:
`bindArgsWith`' check before an unexpected keyword's `TypeError`.  The record's fold takes the keys
that it knows to be immediates and that name none of them with a loop (`posOnlyKeysGap_eq` at the
rule monad). -/
def posOnlyKeysGap [PyPure m V] (kws : Array (V × V × Hash)) (posOnly : Array String) : m Unit :=
  PyPure.segFoldA
    (fun _ e => (PyPure.immViewFast? (m := m) e.1).bind fun
      | .str s' => if posOnly.contains s'.s then none else some ()
      | _ => some ())
    (fun _ (k', _, _) => do
      if let some (.str s') ← PyPure.immView k' then
        if posOnly.contains s'.s then
          PyPure.gap "a keyword that names a positional-only parameter")
    () kws.toList

/-- `bindArgsWith`' step over the keyword entry `e`, with the parameters' values `st.1` so far and
the other keywords `st.2`, the last first. -/
def bindArgsKeyStep [PyReads m V] (qualname : String) (kws : Array (V × V × Hash))
    (nPosOnly : Nat) (varKw : Bool) (names : Array String)
    (st : Array (Option V) × List (String × V)) (e : V × V × Hash) :
    m (Array (Option V) × List (String × V)) := do
  let fail {α : Type} (msg : String) : m α := raiseBuiltin "TypeError" s!"{qualname}() {msg}"
  let (slots, rest) := st
  let (k, v, _) := e
  let s ← match ← PyPure.immView k with
    | some (.str s) => pure s.s
    | some _ => fail "keywords must be strings"
    | none => PyPure.gap "a keyword that is not an exact str"
  match (names.extract nPosOnly names.size).findIdx? (· == s) with
  | some j =>
    if slots[nPosOnly + j]!.isSome then fail s!"got multiple values for argument '{s}'"
    return (slots.set! (nPosOnly + j) (some v), rest)
  | none =>
    if !varKw then
      posOnlyKeysGap kws (names.extract 0 nPosOnly)
      fail s!"got an unexpected keyword argument '{s}'"
    return (slots, (s, v) :: rest)

/-- The result of `bindArgsKeyStep` (and of `bindPyKeyStep`) when the record knows without a
request that the key of `e` is exactly a `str` and the step raises nothing. -/
def bindArgsKeyFast (m : Type → Type 1) [PyPure m V] (nPosOnly : Nat) (varKw : Bool)
    (names : Array String) (st : Array (Option V) × List (String × V)) (e : V × V × Hash) :
    Option (Array (Option V) × List (String × V)) :=
  match PyPure.keyStrFast m e with
  | none => none
  | some ks =>
    match (names.extract nPosOnly names.size).findIdx? (· == ks.s) with
    | some j =>
      if st.1[nPosOnly + j]!.isSome then none else some (st.1.set! (nPosOnly + j) (some e.2.1), st.2)
    | none => if !varKw then none else some (st.1, (ks.s, e.2.1) :: st.2)

/-- The positional defaults of a function whose `__defaults__` tuple is `ds`, for `nPos` positional
parameters: none for the first `nPos - ds.size`, then the tuple's items, in order, as CPython
3.12's `initialize_locals` aligns them. -/
def alignDefaults (nPos : Nat) (ds : Array V) : Array (Option V) :=
  Array.replicate (nPos - ds.size) none ++ ds.map some

/-- **The arguments `args` (a tuple) and `kwargs` (a dict) of a call of the Python function
`qualname` bound to its parameters `names`**, as CPython 3.12's `initialize_locals` binds them,
with its `TypeError`s in its order: the core of `bindArgs` and `bindArgsWithDefaults`.  The first
`nPosOnly` names are positional-only, the first `nPos` positional, and the others keyword-only.
`posDfl` gives each positional parameter's default, or `none`.  `kwDefault i` gives the default of
the keyword-only parameter `i`, or `none`: it is run where CPython reads `kwdefs`, after the checks
for too many and for missing positional arguments, once for each keyword-only parameter that no
argument binds, in order, and before the error for missing keyword-only arguments.  The result is a
tuple: one value per name, then the extra positional arguments if `varPos`, then a new dict of the
other keywords, in their order, if `varKw`.  A keyword that is an object, such as an instance of a
subclass of `str`, stops with a gap: its `__eq__` and `__hash__` could run user code.  So does a
keyword that names a positional-only parameter without `**kw`: CPython's message, which lists every
positional-only parameter that a keyword names, is not modelled yet. -/
def bindArgsWith [PyReads m V] [PyNew m V] (qualname : String) (args kwargs : V)
    (posDfl : Array (Option V)) (kwDefault : Nat → m (Option V))
    (nPosOnly nPos : Nat) (varPos varKw : Bool) (names : Array String) : m V := do
  let fail {α : Type} (msg : String) : m α := raiseBuiltin "TypeError" s!"{qualname}() {msg}"
  let some (.tuple xs) ← PyPure.immView args | PyPure.modelInvariant "bindArgs: args is not a tuple"
  let mut slots : Array (Option V) := Array.replicate names.size none
  let n := min xs.size nPos
  for i in [:n] do
    slots := slots.set! i xs[i]?
  let kws ← PyReads.dictEntries kwargs
  -- The keywords in order, by the record's fold (`bindArgsKeys_eq` at the rule monad).
  let (slots', restRev) ← PyPure.segFoldA (bindArgsKeyFast m nPosOnly varKw names)
    (bindArgsKeyStep qualname kws nPosOnly varKw names) (slots, []) kws.toList
  slots := slots'
  let rest := restRev.reverse.toArray
  let defcount := ((posDfl.extract 0 nPos).filter Option.isSome).size
  let isKwonly (i : Nat) := nPos ≤ i
  if xs.size > nPos && !varPos then
    let kwonlyGiven := ((slots.zipIdx.filter fun (x, i) => isKwonly i && x.isSome)).size
    let given := xs.size
    let (sig, pl) := if defcount > 0 then (s!"from {nPos - defcount} to {nPos}", true)
      else (s!"{nPos}", nPos != 1)
    let kwSig := if kwonlyGiven > 0 then
        s!" positional argument{pluralS given} (and {kwonlyGiven} keyword-only argument{pluralS kwonlyGiven})"
      else ""
    fail s!"takes {sig} positional argument{if pl then "s" else ""} but {given}{kwSig} {if given == 1 && kwonlyGiven == 0 then "was" else "were"} given"
  -- Missing positional parameters, then their defaults.
  let mRequired := nPos - defcount
  let missingPos := (names.zipIdx.filter fun (_, i) => i < mRequired && slots[i]!.isNone).map (·.1)
  if !missingPos.isEmpty then
    fail s!"missing {missingPos.size} required positional argument{pluralS missingPos.size}: {missingList missingPos}"
  -- Defaults of the other parameters, and the missing keyword-only ones.
  let mut missingKw : Array String := #[]
  for h : i in [:names.size] do
    if slots[i]!.isNone then
      if isKwonly i then
        match ← kwDefault i with
        | some d => slots := slots.set! i (some d)
        | none => missingKw := missingKw.push names[i]
      else if let some d := posDfl[i]?.join then
        slots := slots.set! i (some d)
  if !missingKw.isEmpty then
    fail s!"missing {missingKw.size} required keyword-only argument{pluralS missingKw.size}: {missingList missingKw}"
  let mut out : Array V := #[]
  for x in slots do
    let some v := x | PyPure.modelInvariant "bindArgs: a parameter without a value"
    out := out.push v
  if varPos then out := out.push (PyPure.imm (m := m) (.tuple (xs.extract nPos xs.size)))
  if varKw then
    let d ← PyPure.allocDict
    for (k, v) in rest do
      PyNew.dictSetNew d (PyPure.imm (m := m) (.str (.ofString k))) v none fun _ => pure false
    out := out.push d
  pure (PyPure.imm (m := m) (.tuple out))

/-- The arguments `args` (a tuple) and `kwargs` (a dict) of a call of the Python function
`qualname` bound to its parameters `names` (`py.bindArgs`), as `bindArgsWith` binds them, where
`defaults` gives each name's default or `undef`. -/
def bindArgs [PyReads m V] [PyNew m V] (qualname : String) (args kwargs defaults : V)
    (nPosOnly nPos : Nat) (varPos varKw : Bool) (names : Array String) : m V := do
  let some (.tuple dfl) ← PyPure.immView defaults |
    PyPure.modelInvariant "bindArgs: defaults is not a tuple"
  let mut opt : Array (Option V) := #[]
  for d in dfl do
    opt := opt.push (if ← PyPure.isUndef d then none else some d)
  bindArgsWith qualname args kwargs opt (fun i => pure opt[i]?.join) nPosOnly nPos varPos varKw
    names

/-- The arguments `args` (a tuple) and `kwargs` (a dict) of a call of the Python function
`qualname` with defaults bound to its parameters `names` (`py.bindArgsWithDefaults`), as
`bindArgsWith` binds them: `defaults`, its `__defaults__` (a tuple or `None`), gives the last
positional parameters their defaults, and `kwdefaults`, its `__kwdefaults__` (a dict or `None`),
gives a keyword-only parameter that no argument binds the entry of its name, read then.  A dict
whose keys may run user code stops with a gap when an entry is read. -/
def bindArgsWithDefaults [PyReads m V] [PyNew m V] (qualname : String)
    (args kwargs defaults kwdefaults : V) (nPosOnly nPos : Nat) (varPos varKw : Bool)
    (names : Array String) : m V := do
  let ds ← match ← PyPure.immView defaults with
    | some (.tuple ds) => pure ds
    | some .none => pure #[]
    | _ => PyPure.modelInvariant "bindArgsWithDefaults: defaults is neither a tuple nor None"
  if nPos < ds.size then
    PyPure.modelInvariant "bindArgsWithDefaults: more defaults than positional parameters"
  let noKwdefaults := (← PyPure.immView kwdefaults) matches some .none
  let kwDefault (i : Nat) : m (Option V) :=
    if noKwdefaults then pure none
    else PyReads.dictFind kwdefaults (PyPure.imm (m := m) (.str (.ofString names[i]!))) none
      fun _ =>
        PyPure.gap "a function's __kwdefaults__ whose keys may run user code is not modelled yet"
  bindArgsWith qualname args kwargs (alignDefaults nPos ds) kwDefault nPosOnly nPos varPos varKw
    names

end

end

end StrataPython.Dyn.Sem.Proto
