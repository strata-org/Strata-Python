/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.Sem.Table
public import StrataDyn.Exec.Run
public import StrataPython.Dyn.Sem.Exceptions
public import StrataPython.Dyn.Sem.ModelStart

set_option autoImplicit false

/-!
# Running a translated program, and its trace

`runModuleThen` runs the body of a translated module with `PySem`, then each named function of
the same module, each from where the previous run ended (`runPreparedFrom`), and prints what
the runs did, in the text that CPython's side (`StrataPythonTest/Dyn/trace.py`) prints too:

```
--- stdout <n>
<the n characters that the program printed, then one newline>
--- outcome
ok                       (or: raised <ExcType>: <str(exc)>, and a line "  context <ExcType>"
                          or "  cause <ExcType>" per link of the exception's chain; str(exc)
                          with each backslash doubled and each line break written as \n)
--- globals
<name> = <render>        (sorted by name: every global but the dunder names, and __name__,
                          __doc__ and __annotations__ if set)
```

A gap prints `--- gap <message>` in place of the outcome (after a line `raised <ExcType>` when the
run raised an exception whose type is known), or in place of the first global that can't be
rendered, which ends the trace; a run out of fuel prints `--- out of fuel`, and any other
fault `--- fault <fault>`.
`render` gives `None`, `bool`, `int`, `float` (its `repr`), `str` and `bytes` (their `repr`),
lists, tuples, dicts, sets and frozensets in full (a set's members sorted by their render, so that
an order that depends on the hash seed shows no difference), `range` and `slice` as their `repr`,
`Ellipsis` and `NotImplemented`, `<class 'Q'>` for a class, `<T object>` for any other object of
type `T` (a function object, a built-in function), and `...` for an object inside itself. A value
that holds a symbolic hash renders as a gap, since its number differs between runs.
-/

namespace StrataPython.Dyn.Sem

open Strata.Dyn Strata.Dyn.Exec

@[expose] public section

/-- How to run a program. -/
structure RunOptions where
  /-- The steps a run may take. -/
  fuel : Nat := 1000000000
  /-- The run's model modules (`startRun`). -/
  models : StrataPython.Dyn.RunModels := {}

/-- A render that may stop with a gap's message. -/
abbrev RenderM := Except String

/-- The `repr` of an `int`, or a gap for one too long to print. -/
def intText (i : Int) : RenderM String :=
  match Format.intRepr i with
  | .ok s => pure s
  | .error _ => throw "the repr of an int with too many digits"

/-- The name of the class `cls` of an object, for `<T object>` and an exception's type. -/
def className (st : ObjStore Run) (cls : Value) : String :=
  match cls with
  | .builtin b => b.info.name
  | .obj id => match st.get? id with
    | some { payload := .cls c, .. } => c.qualname
    | _ => "?"
  | _ => "?"

/-- `render v`, with `fuel` the depth of nesting left and `seen` the objects being rendered, and `t`
the run's model table. -/
def renderN (st : ObjStore Run) (t : ModelTable) : Nat → List ObjId → Value → RenderM String
  | 0, _, _ => throw "a value nested deeper than the trace prints"
  | fuel + 1, seen, v =>
    let r := renderN st t fuel seen
    match v with
    | .none => pure "None"
    | .bool b => pure (if b then "True" else "False")
    | .int i => intText i
    | .float bits => pure (Format.floatRepr bits)
    | .str s => pure (Format.strRepr s.s)
    | .bytes b => pure (Format.bytesRepr b)
    | .tuple xs => do
      let parts ← xs.toList.mapM r
      pure (if parts.length == 1 then s!"({parts.head!},)" else s!"({", ".intercalate parts})")
    | .symHash _ => throw "the number of a symbolic hash"
    | .builtin b =>
      if b.info.kind == .type then pure s!"<class '{b.info.name}'>"
      else match v.classOfImm with
        | some (.builtin c) => pure s!"<{c.info.name} object>"
        | _ => throw s!"the trace does not render the built-in {b.info.name}"
    | .descr _ _ k => pure s!"<{k.descrType.info.name} object>"
    | .bound _ _ _ .tpNew => throw "a type's tp_new outside a class call"
    | .bound _ _ _ k => pure s!"<{k.boundType.info.name} object>"
    | .method .. => pure "<method object>"
    | .ellipsis => pure "Ellipsis"
    | .marker n => pure s!"<marker {n}>"
    -- A model module's attribute stands for an SDK's object, whose type the trace can't name.
    | .model m n _ => throw s!"the trace does not render the model attribute {m}.{n}"
    | .notImplemented => pure "NotImplemented"
    | .range a b c => do
      if c == 1 then pure s!"range({← intText a}, {← intText b})"
      else pure s!"range({← intText a}, {← intText b}, {← intText c})"
    | .slice a b c => do pure s!"slice({← r a}, {← r b}, {← r c})"
    | .obj id =>
      if seen.contains id then pure "..." else
      let r' := renderN st t fuel (id :: seen)
      -- A class of the run, or an instance of one, stands for an SDK's object, which the trace
      -- can't print.
      match t.objIn? st id with
      | some k => throw s!"the trace does not render {k.what}"
      | none =>
      match st.get? id with
      | some { cls := .builtin .list, payload := .list xs _, .. } => do
        pure s!"[{", ".intercalate (← xs.toList.mapM r')}]"
      | some { cls := .builtin .dict, payload := .dict t, .. } => do
        let parts ← t.live.toList.mapM fun (e, x) => do pure s!"{← r' e.key}: {← r' x}"
        pure s!"\{{", ".intercalate parts}}"
      | some { cls := .builtin .«set», payload := .set t, .. } => do
        let parts := ((← t.active.mapM fun (_, _, k) => r' k).toArray.qsort (· < ·)).toList
        pure (if parts.isEmpty then "set()" else s!"\{{", ".intercalate parts}}")
      | some { cls := .builtin .«frozenset», payload := .frozenset t _, .. } => do
        let parts := ((← t.active.mapM fun (_, _, k) => r' k).toArray.qsort (· < ·)).toList
        pure (if parts.isEmpty then "frozenset()" else s!"frozenset(\{{", ".intercalate parts}})")
      | some { payload := .cls c, .. } => pure s!"<class '{c.qualname}'>"
      | some o => pure s!"<{className st o.cls} object>"
      | none => throw s!"object {id} does not exist"
    | v => throw s!"the trace does not render {reprStr v}"

/-- `render v` in the world `w`. -/
def render (w : World Run) (v : Value) : RenderM String := renderN w.store w.modules.models 100 [] v

/-- Whether a user class of the MRO `mro`, before its first built-in class, defines `name`, or has
a namespace that the trace can't read: `name` is gapped, or a key of the namespace is one whose
comparison may run code (an object not exactly of a built-in type, or a frozenset: `plainKeys`
fails), such as an instance of a subclass of `str`, under which CPython finds the name
(`nsEntry?`'s reading). -/
def userDefines (st : ObjStore Run) (name : String) (mro : List Value) : Bool :=
  mro.takeWhile (!· matches .builtin _) |>.any fun v => match v with
    | .obj cid => match st.get? cid with
      | some { payload := .cls c, .. } => c.gapped.contains name || match st.get? c.ns with
        | some { payload := .dict t, .. } => !t.plainKeys || (t.strEntry? name).isSome
        | _ => true
      | _ => true
    | _ => false

/-- An instance of a subclass of `str` as the `str` of its built-in part, when the special method
`slot` (`__str__` or `__repr__`) of its class is `str`'s, which gives that part's text and runs no
code of the program; any other value, an instance of a class whose MRO isn't finished
(`readying`, `failed`), and one of a class that a running `__bases__` write has recomputed
(`reset`), as it is. -/
def strPartImm (st : ObjStore Run) (slot : String) (v : Value) : Value :=
  match v with
  | .obj id => match st.get? id with
    | some { cls := .obj cid, payload := .str s, .. } => match st.get? cid with
      | some { payload := .cls c, .. } => match c.mro with
        | .c3 t | .custom t =>
          let mro := Value.obj cid :: t.toList
          if ((mro.find? (· matches .builtin _)) matches some (.builtin .str)) &&
              !userDefines st slot mro then .str s
          else v
        | .readying | .failed | .reset _ => v
      | _ => v
    | _ => v
  | _ => v

/-- The built-in class whose `name` the classes `mro` give, as `_PyType_Lookup` finds it: the first
class whose namespace holds `name` (`Builtin.ownNames` for a built-in class); `none` when that is
a user class, or a user class before it has a namespace that the trace can't read. -/
def builtinOwner? (st : ObjStore Run) (name : String) : List Value → Option Builtin
  | [] => none
  | .builtin b :: rest =>
    if b.ownNames.any (·.1 == name) then some b else builtinOwner? st name rest
  | v :: rest => if userDefines st name [v] then none else builtinOwner? st name rest

/-- `str(e)` for an exception `e` of the class `cls`: for a user class, that of the built-in class
whose `__str__` it inherits (`builtinOwner?`), such as `KeyError` for `class E(ValueError,
KeyError)`; `none` when a user class defines it first (a user `__str__` runs code that the trace
can't run), when the class's MRO isn't finished (`readying`, `failed`), or when a running
`__bases__` write has recomputed it (`reset`). An `ImportError` whose `msg` is a `str` gives it,
as `ImportError.__str__` does. An argument that is an instance of a subclass of `str` has a text
when the method that gives it is `str`'s (`strPartImm`). -/
def excStrOf (st : ObjStore Run) (cls : Value) (e : ExcState) : Option String :=
  let builtinStr (b : Value) : Option String := match b with
    | .builtin bt =>
      if bt.info.mro.contains .ImportError then
        match ((e.fields.find? (·.1 == "msg")).map (·.2) : Option Value) with
        | some (.str s) => some s.s
        | _ => excStr b e.args (strPartImm st)
      else excStr b e.args (strPartImm st)
    | _ => none
  match cls with
  | .obj id => match st.get? id with
    | some { payload := .cls c, .. } =>
      match c.mro with
      | .c3 t | .custom t =>
        (builtinOwner? st "__str__" (cls :: t.toList)).bind fun b => builtinStr (.builtin b)
      | .readying | .failed | .reset _ => none
    | _ => none
  | _ => builtinStr cls

/-- `raised <ExcType>` for the exception `v`, the start of its outcome line, if its type's name
holds no line break. -/
def excTypeLine (st : ObjStore Run) (v : Value) : Option String :=
  match v with
  | .obj id => match st.get? id with
    | some { cls, payload := .exc _, .. } =>
      let name := className st cls
      if name.contains '\n' then none else some s!"raised {name}"
    | _ => none
  | _ => none

/-- The characters that `escapeLine` writes for `c`: a backslash doubled, a line break as `\n`,
any other character as it is. -/
def escapeChar (c : Char) : List Char :=
  if c == '\\' then ['\\', '\\'] else if c == '\n' then ['\\', 'n'] else [c]

/-- `s` on one line, as `trace.py` writes an exception's text: each backslash doubled and each
line break written as `\n`, so that two different texts never give the same line
(`escapeLine_injective`, `escapeLine_no_line_break`). -/
def escapeLine (s : String) : String := String.ofList (s.toList.flatMap escapeChar)

/-- The outcome section of an exception: its type and its escaped `str`, then the types along its
chain, a `cause` before a `context` as CPython prints them, `fuel` the links left. -/
def excLines (st : ObjStore Run) : Nat → Value → RenderM (List String)
  | 0, _ => pure []
  | fuel + 1, .obj id =>
    match st.get? id with
    | some { cls, payload := .exc e, .. } => do
      let name := className st cls
      -- A line break in a type's name would let it forge a section's header, such as a gap's.
      if name.contains '\n' then throw "an exception type whose name has a line break"
      let some str := excStrOf st cls e | throw s!"the str() of an uncaught {name}"
      let lines := s!"raised {name}: {escapeLine str}" :: excChain st fuel [id] e
      -- So would one in the name of a type along the chain.
      if lines.any (·.contains '\n') then throw "an exception type whose name has a line break"
      pure lines
    | _ => throw "an exception that is not an exception object"
  | _, v => throw s!"an exception that is not an object: {reprStr v}"
where
  /-- The types along the chain of `e`, up to an exception of `seen`, as CPython's traceback
  printer stops at one. -/
  excChain (st : ObjStore Run) : Nat → List ObjId → ExcState → List String
    | 0, _, _ => []
    | fuel + 1, seen, e =>
      let link : Option (String × Value) :=
        match e.cause with
        | .none => if e.suppressContext then none else match e.context with
          | .none => none
          | c => some ("context", c)
        | c => some ("cause", c)
      match link with
      | none => []
      | some (kind, .obj id) => if seen.contains id then [] else match st.get? id with
        | some { cls, payload := .exc e', .. } =>
          s!"  {kind} {className st cls}" :: excChain st fuel (id :: seen) e'
        | _ => []
      | some _ => []

/-- The lines of the globals section: every entry of the namespace dict of `module` but the dunder
names, and `__name__`, `__doc__` and `__annotations__` if set, sorted by name, an `undef` value
skipped.  A global that can't be rendered ends the section with its gap's line, after the globals
before it; a key that is not an exact `str`, which only an IR program can store, gives a gap line. -/
def globalLines (w : World Run) (module : String) : List String :=
  match w.modules.map[module]? with
  | some { dict := some d, .. } => match w.store.get? d with
    | some { payload := .dict t, .. } =>
      let named := t.live.toList.filterMap fun (en, v) => match en.key with
        | .str s => some (s.s, v)
        | _ => none
      if named.length != t.live.size then ["--- gap a global whose name is not an exact str"]
      else go ((named.filter fun (n, _) =>
          !(n.startsWith "__" && n.endsWith "__") || n == "__name__" || n == "__doc__" ||
            n == "__annotations__").toArray.qsort (fun a b => a.1 < b.1)).toList
    | _ => ["--- gap a module's dict that is not a dict"]
  | _ => []
where
  go : List (String × Value) → List String
    | [] => []
    | (n, v) :: rest => match v with
      | .undef _ => go rest
      | v => match render w v with
        | .ok s =>
          -- A line break would let the text forge a section's header, such as a gap's.
          if s.contains '\n' then ["--- gap a render with a line break"]
          else s!"{n} = {s}" :: go rest
        | .error msg => [s!"--- gap {msg}"]

/-- A render's text, or the gap's line, also for a text with a line break, which could forge a
section's header. -/
def renderOr (r : RenderM String) : String :=
  match r with
  | .ok s => if s.contains '\n' then "--- gap a render with a line break" else s
  | .error msg => s!"--- gap {msg}"

/-- The line of a fault. -/
def faultLine (f : Fault) : String :=
  match f with
  | .gap msg => s!"--- gap {msg}"
  | .outOfFuel => "--- out of fuel"
  | f => s!"--- fault {repr f}"

/-- The sections of a run of a module's body: its stdout, its outcome and the globals of
`module`; and whether the trace ends there, at a gap of the outcome or of the globals. -/
def bodySections (module : String) (o : Outcome PySem.model) : List String × Bool :=
  -- The program's output exactly as it printed it, so that an output that differs only in its
  -- final newline differs in the trace too.  The header gives its length in characters, so that a
  -- reader of the trace never takes a line of the output for a section's header.
  let out := String.join o.snapshot.world.out.pieces.toList
  let stdout := [s!"--- stdout {out.length}\n{out}"]
  match o.result with
  | .fault f => (stdout ++ [faultLine f], false)
  | .ok _ =>
    let globals := "--- globals" :: globalLines o.snapshot.world module
    let gapped := globals.getLast?.any (·.startsWith "--- gap ")
    match o.read? (Except Value Value) with
    | some (.ok _) => (stdout ++ ["--- outcome", "ok"] ++ globals, gapped)
    | some (.error e) => match excLines o.snapshot.world.store 100 e with
      | .ok ls => (stdout ++ "--- outcome" :: ls ++ globals, gapped)
      -- The section's header comes first: the run has ended, so its output is complete.  The
      -- exception's type comes before the gap, so that the gap can't hide a wrong outcome.
      | .error msg => (stdout ++ "--- outcome" :: (excTypeLine o.snapshot.world.store e).toList ++
          [s!"--- gap {msg}"], true)
    | none => (stdout ++ ["--- fault a result that is not an Except"], false)

/-- The section of a named function's run: its rendered return value, the exception it
raised, or its fault. -/
def resultSection (name : Name) (o : Outcome PySem.model) : List String :=
  let head := s!"--- result {nameStr name}"
  match o.result with
  | .fault f => [head, faultLine f]
  | .ok _ => match o.read? (Except Value Value) with
    | some (.ok v) => [head, renderOr (render o.snapshot.world v)]
    | some (.error e) => match excLines o.snapshot.world.store 100 e with
      | .ok ls => head :: ls
      | .error msg => [head, s!"--- gap {msg}"]
    | none => [head, "--- fault a result that is not an Except"]

/-- The entry `name` of the namespace dict of the translated module `module` in `w`, as
`Prim.moduleGlobal` reads it, or `none`: also when the dict holds or has held a key that is not an
exact `str` (its `strKeys` flag is false, and a deletion doesn't set it back), so that a reader fails closed, and when the entry is `undef`. -/
def World.moduleGlobal? (w : World Run) (module name : String) :
    Option Value := do
  let { dict := some d, .. } ← w.modules.map[module]? | none
  let { payload := .dict t, .. } ← w.store.get? d | none
  unless t.strKeys do none
  match t.strEntry? name with
  | some (.undef _) => none
  | v => v

/-- Whether every key written to the namespace dict of the translated module `module` in `w`, if it
has one, since the dict was made or cleared, is an exact `str` (its `strKeys` flag, which a deletion
doesn't set back). -/
def World.moduleStrKeys (w : World Run) (module : String) : Bool :=
  match w.modules.map[module]?.bind (·.dict) with
  | none => true
  | some d =>
    match w.store.get? d with
    | some { payload := .dict t, .. } => t.strKeys
    | _ => false

/-- The first adapter of `rm`, of an attribute or of a method (`RunModels.adapters`), whose name
the adapters' module, in the snapshot `s`, doesn't bind to a function object of its function of
that name (`isAdapterObj`): a later assignment of the name, a decorator, a `del`, or an `undef`
entry. -/
def unboundAdapter? (lm : LModule PySem.model.at) (rm : StrataPython.Dyn.RunModels)
    (s : Snapshot PySem.model.at) : Option String :=
  rm.adapters.find? fun f =>
    let bound := do
      let .obj id ← s.world.moduleGlobal? StrataPython.Dyn.ModelModules.adapters f | none
      s.world.store.get? id
    !bound.any (isAdapterObj (adapterIndex lm) f)

/-- **The snapshot that a run of `lm`'s function `entry` with the model modules `rm` starts from**,
with the fuel `fuel`; or the trace's line of why it doesn't run. With no model module and no
class, the initial snapshot. Otherwise the world that `modelStart` makes, after the body of the
adapters' module, if `lm` has one, has run from it, so that the adapters find the globals that it
binds. The SDK counts as imported before the program starts, so what the body prints is no output
of the program: the snapshot holds none. These run no program:
* a set that the start refuses;
* a set with a module of the program or a package above one (`programModule?`), whose names would
  read as the model's;
* a set with a class beside a module of the program whose name starts with `<`, which the run
  keeps for its model classes' modules (`reservedModule?`);
* an entry of the adapters' module;
* a body of the adapters' module that raises or faults;
* a body of the adapters' module after which that module's dict holds or has held a key that is
  not an exact `str`;
* a body of the adapters' module after which that module binds an adapter's name to anything but
  a function object of its function of that name, which a call of the attribute calls. -/
def startRun {lm : LModule PySem.model.at} (hw : WF lm) (rm : StrataPython.Dyn.RunModels)
    (entry : Name) (fuel : Nat) : Except String (Snapshot PySem.model.at) :=
  if rm.modules.isEmpty && rm.classes.isEmpty then .ok .initial else
  -- The check comes first, so that a refusal below names only modules of one line; a name of the
  -- program's, which no check reads, is escaped (`ModelModules.lineSafe`).
  if let .error msg := rm.check then .error s!"--- refused model modules: {msg}" else
  if StrataPython.Dyn.ModelModules.inAdapters entry then
    .error s!"--- refused model modules: the program's entry \
      {StrataPython.Dyn.ModelModules.lineSafe (nameStr entry)} is a function of the adapters' module"
  else
  if let some (k, p) := programModule? lm rm then
    .error s!"--- refused model modules: the model module {k} is the program's module \
      {StrataPython.Dyn.ModelModules.lineSafe p}, or a package above it"
  else
  if let some m := if (StrataPython.Dyn.ModelClasses.flat rm.classes).isEmpty then none
      else reservedModule? lm then
    .error s!"--- refused model modules: the module \
      {StrataPython.Dyn.ModelModules.lineSafe m} of the program has a name that starts with `<`, \
      which the run keeps for the modules of its model classes"
  else
  match modelStart lm rm with
  | .error msg => .error s!"--- refused model modules: {msg}"
  | .ok w =>
    match lm.funcIndex StrataPython.Dyn.ModelModules.adaptersBody with
    | none => .ok ⟨{}, w⟩
    | some j =>
      let o : Outcome PySem.model := runPrepared hw j #[] fuel (fun _ => 0) ⟨{}, w⟩
      match o.result with
      | .fault f => .error (faultLine f)
      | .ok _ => match o.read? (Except Value Value) with
        | some (.ok _) =>
          let s := o.snapshot
          if !s.world.moduleStrKeys StrataPython.Dyn.ModelModules.adapters then
            .error "--- refused model modules: after its body, the adapters' module's dict holds or \
              has held a key that is not an exact str"
          else
            match unboundAdapter? lm rm s with
            | some f => .error s!"--- refused model modules: after its body, the adapters' module \
                doesn't bind {f} to its function {f}"
            | none => .ok { s with world := { s.world with out := {} } }
        | _ => .error "--- refused model modules: the body of the adapters' module raised"

/-- **Run the body `body` of the translated module `prog`, whose module is `module`, then each
function of `fns`**, each from where the previous run ended (`runPreparedFrom`), and print the
trace.  Each function of `fns` takes no parameters.  After a run that faulted, the remaining
functions run nothing, and their sections show that fault.  A gap in the body's outcome or
globals ends the trace.  With model modules, the body runs from the start that `startRun` gives,
or not at all. -/
def runModuleThen {α : Type} (prog : Module Py.env α) (body : Name) (module : String)
    (fns : List Name) (opts : RunOptions := {}) : String :=
  match prepare PySem.model prog body with
  | .error f => faultLine f
  | .ok ⟨lm, hw, i⟩ =>
    match startRun hw opts.models body opts.fuel with
    | .error line => line ++ "\n"
    | .ok snap =>
    let o := runPrepared hw i #[] opts.fuel (fun _ => 0) snap
    let (body, ended) := bodySections module o
    if ended then "\n".intercalate body ++ "\n" else
    let (_, rest) := fns.foldl (init := (o, ([] : List String))) fun (prev, acc) f =>
      match lm.funcIndex f with
      | none => (prev, acc ++ [s!"--- result {nameStr f}", s!"--- fault no function {nameStr f}"])
      | some j => match runPreparedFrom hw j prev #[] opts.fuel with
        | .ok o' => (o', acc ++ resultSection f o')
        | .error p => (p, acc ++ resultSection f p)
    "\n".intercalate (body ++ rest) ++ "\n"

end

end StrataPython.Dyn.Sem
