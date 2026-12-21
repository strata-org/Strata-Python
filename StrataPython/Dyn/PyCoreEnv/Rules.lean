/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
public import StrataPython.Dyn.PyCoreEnv
public import StrataPython.Dyn.Sem.Table
public import StrataPython.Dyn.Sem.Contracts.Ops
public import StrataPython.Dyn.Sem.ClassNames

set_option autoImplicit false

/-!
# Executable rules of the typed Python environment

The rules of `PyCoreEnv`'s own operations, over the Python semantics' world and values
(`StrataPython/Dyn/Sem/`), so that a typed module runs on the same machine as the translator's
module it was specialised from, and the two can be compared run by run.  `Py`'s operations keep
their rules (`Sem/Rules/`).

The central rule: **a typed operation is Python's operation on its operands boxed**.  Each rule
is the Python semantics' own computation for the operation it specialises, applied to the
`Value`s its typed operands stand for, with the result unboxed: `pyc.intMod` is `%` on two
`int`s, `pyc.dictGet` is a subscript of a dict by a `str`, `pyc.listComp` is the list
comprehension over a list.  So where the specialiser's choice is right, the typed module and the
translator's module do the same thing, by construction of the rules, and a difference in a run
is a wrong choice or a wrong fixture, below the recursion limits: the Python semantics counts
frames and C levels and stops with a gap past their limits, where a typed call counts no frame
and a typed rule need not stop (`PyCoreEnv`).  What is the typed environment's own:

* a type is a value of the class its type states, by representation: a register is the base
  value (`Int`, `Bool`, `String`), and a reference type holds the `Value` it names
  (`ListRef.obj`), so an injection and a downcast keep the object;
* a downcast checks the class, and for a dict the slice of `str` keys, and is a failure off it;
* a partial operation's total form is a failure off its domain, decided by the domain's rule
  before any effect, so that it allocates no exception and changes nothing, and the raising
  form's computation on it (`onDomain`); its domain is computed directly, without raising;
* `pyc.assert` is a failure where its condition does not hold.

A failure (`Fault.failure`) of a downcast or of a total form off its domain is a run that a
well-defined typed module does not have.  A failed `pyc.assert` is a failure too, but a finding:
an obligation that nothing established does not hold, which a theorem about typed runs may not
excuse as a run the module does not have.  The rules
run at Python's levels of effect, which may be above an operation's declared effect:
`PyCoreEnv/TableCert.lean` proves that each that is not a pure function stays within `writes`,
which bounds every update, so that none changes an existing object's class, a tuple's contents, or
a function's code and captures, but not that it stays within its declaration.  The two predicates only a contract
applies, `pyc.isFresh` and `pyc.isInitialClass`, have no rule: contracts do not run.  The list
quantifier `pyc.listAll`, which its row admits in contracts only, has one, `py.allIn`'s loop over the list's
elements, so that its meaning runs where a body applies it.
-/

namespace StrataPython.Dyn.PyCoreRules

open Strata.Dyn.Exec StrataPython.Dyn.Sem

@[expose] public section

/-- A reference to an exact `list`: its object. -/
structure ListRef where
  obj : Value
  deriving Repr, Inhabited

/-- A reference to an exact `dict` with only `str` keys: its object. -/
structure DictRef where
  obj : Value
  deriving Repr, Inhabited

/-- An exact `tuple`: its value, an immediate of the semantics. -/
structure TupleRef where
  tup : Value
  deriving Repr, Inhabited

/-- A reference to a `list_iterator`: its object. -/
structure IterRef where
  obj : Value
  deriving Repr, Inhabited

attribute [dyn_type PyCoreEnv.ListRef] ListRef
attribute [dyn_type PyCoreEnv.DictRef] DictRef
attribute [dyn_type PyCoreEnv.TupleRef] TupleRef
attribute [dyn_type PyCoreEnv.IterRef] IterRef

variable {σ : Type} [Store σ] [Decode σ] {ε : Eff} {E : Type} [PyLang σ ε]

/-- **A total form**: a failure where `defined`, the operation's domain, does not hold, which a
well-defined module does not reach, decided before `m` runs, so that it has no effect; else the
raising form's computation `m`, whose exception, which the domain excludes, is a failure too. -/
@[inline] def onDomain {e : Effects.Level} {α : Type} (op : String) (defined : Sem ε E Bool)
    (m : PyM σ e true α) : Sem ε E α := do
  let offDomain : Sem ε E α := semanticFailure s!"{op}: off its domain"
  if !(← defined) then offDomain else m.1 #[] ⟨0⟩ pure fun _ => offDomain

/-- `v` if `ok`, else a failure that names the downcast `op`. -/
@[inline] def checked {α : Type} (op : String) (ok : Bool) (v : α) : Sem ε E α :=
  if ok then pure v else semanticFailure s!"{op}: the value is not of its class"

/-- Whether `v` is an object whose class is exactly the built-in `b`, by the class the store
records (`Prim.classOfRaw`): an instance of a class of the run is not. -/
def isExactly (v : Value) (b : Builtin) : PyM σ .reads true Bool := do
  match v with
  | .obj _ => return (← Prim.classOfRaw v) == .builtin b
  | _ => return (← Proto.builtinClass? v) == some b

/-- Whether `v` is a class. A symbolic hash has type `int` whatever its number. The registry
distinguishes a model class from its instances. Other values use Python's lookup (`Proto.isType`). -/
def isClassObj (v : Value) : PyM σ .reads true Bool := do
  if v matches .symHash _ then
    -- Keep the check that the hash source is address-free, without demanding its unknown number.
    discard <| PyPure.immViewAll v
    return false
  match ← Prim.modelObjOf? v with
  | some (.cls _) => return true
  | some (.inst _) => return false
  | none => Proto.isType v

/-! ## Coercions -/

@[dyn_sem PyCoreEnv.typeIs] def typeIs (v : Value) (classes : Array String) : Sem ε E Bool := do
  -- Every name first, so that whether the test is defined does not depend on their order: a
  -- name of no class, or of a model's class that is a builtin class or a metaclass, is off its
  -- domain, as Core tests a model's class on an instance, not on a builtin's value or a class.
  let r ← runTotalFree "pyc.typeIs" #[] (do
    let mut objects := #[]
    for n in classes do
      match ← classDenoted n with
      | .error why => return .error why
      | .ok c => objects := objects.push c
    let t ← Prim.classOfRaw v
    for c in objects do
      if (← PyPure.identical t c) == .yes then return .ok true
    return .ok false : PyM σ .reads true (Except String Bool))
  match r with
  | .ok b => pure b
  | .error why => semanticFailure s!"pyc.typeIs: {why}"

@[dyn_sem PyCoreEnv.listVal] def listVal (list : ListRef) : Value := list.obj
@[dyn_sem PyCoreEnv.dictVal] def dictVal (dict : DictRef) : Value := dict.obj
@[dyn_sem PyCoreEnv.tupleVal] def tupleVal (tuple : TupleRef) : Value := tuple.tup

@[dyn_sem PyCoreEnv.asInt] def asInt (v : Value) : Sem ε E Int :=
  match v with
  | .int i => pure i
  | .symHash _ => semanticGap "pyc.asInt: an int whose number the model does not know"
  | _ => semanticFailure "pyc.asInt: the value is not exactly an int"

@[dyn_sem PyCoreEnv.asStr] def asStr (v : Value) : Sem ε E String :=
  match v with
  | .str s => pure s.s
  | _ => semanticFailure "pyc.asStr: the value is not exactly a str"

@[dyn_sem PyCoreEnv.asBool] def asBool (v : Value) : Sem ε E Bool :=
  match v with
  | .bool b => pure b
  | _ => semanticFailure "pyc.asBool: the value is not exactly a bool"

@[dyn_sem PyCoreEnv.asList] def asList (v : Value) : Sem ε E ListRef := do
  checked "pyc.asList" (← runTotalFree "pyc.asList" #[]
    (isExactly v .list : PyM σ .reads true Bool)) ⟨v⟩

@[dyn_sem PyCoreEnv.asDict] def asDict (v : Value) : Sem ε E DictRef := do
  checked "pyc.asDict" (← runTotalFree "pyc.asDict" #[] (do
    if !(← isExactly v .dict) then return false
    return (← PyReads.dictEntries v).all fun (k, _, _) => k matches .str _
    : PyM σ .reads true Bool)) ⟨v⟩

@[dyn_sem PyCoreEnv.asTuple] def asTuple (v : Value) (length : Int) : Sem ε E TupleRef :=
  match v with
  | .tuple xs => checked "pyc.asTuple" ((xs.size : Int) == length) ⟨v⟩
  | _ => semanticFailure "pyc.asTuple: the value is not exactly a tuple"

/-! ## Booleans and integers -/

@[dyn_sem PyCoreEnv.boolNot] def boolNot (operand : Bool) : Bool := !operand
@[dyn_sem PyCoreEnv.intEq] def intEq (lhs rhs : Int) : Bool := lhs == rhs
@[dyn_sem PyCoreEnv.intLt] def intLt (lhs rhs : Int) : Bool := decide (lhs < rhs)
@[dyn_sem PyCoreEnv.intLe] def intLe (lhs rhs : Int) : Bool := decide (lhs ≤ rhs)
@[dyn_sem PyCoreEnv.intGt] def intGt (lhs rhs : Int) : Bool := decide (lhs > rhs)
@[dyn_sem PyCoreEnv.intGe] def intGe (lhs rhs : Int) : Bool := decide (lhs ≥ rhs)
@[dyn_sem PyCoreEnv.intAdd] def intAdd (lhs rhs : Int) : Int := lhs + rhs

/-- `lhs % rhs` on two `int`s, as Python computes it. -/
def modOf (lhs rhs : Int) : PyM σ .reads true Int := do
  match ← PyReads.numBinary .mod (Value.int lhs) (Value.int rhs) with
  | some (Value.int i) => pure i
  | _ => PyPure.modelInvariant "pyc.intMod: % of two ints is not an int"

@[dyn_sem PyCoreEnv.intMod] def intMod (lhs rhs : Int) (err : Target E [Value]) : Sem ε E Int :=
  runRuleFree err #[] (modOf lhs rhs)

@[dyn_sem PyCoreEnv.intModDefined] def intModDefined (_lhs rhs : Int) : Bool := rhs != 0

@[dyn_sem PyCoreEnv.intModTotal] def intModTotal (lhs rhs : Int) : Sem ε E Int :=
  onDomain "pyc.intModTotal" (pure (intModDefined lhs rhs)) (modOf (σ := σ) lhs rhs)

/-- `format(x, "")` of an `int`: its decimal digits, as `str(x)` gives them, or the `ValueError`
past the limit on integer string conversion.  It reads no state, not even the recursion depth,
which `str` of an `int` counts in the Python semantics (`PyCoreEnv`). -/
def formatOf (x : Int) : PyM σ .reads true String :=
  match Format.intRepr x with
  | .ok s => pure s
  | .error f => Prim.raiseFailure f

@[dyn_sem PyCoreEnv.intFormat] def intFormat (x : Int) (err : Target E [Value]) : Sem ε E String :=
  runRuleFree err #[] (formatOf x)

@[dyn_sem PyCoreEnv.intFormatDefined] def intFormatDefined (x : Int) : Bool := Format.intReprDefined x

@[dyn_sem PyCoreEnv.intFormatTotal] def intFormatTotal (x : Int) : Sem ε E String :=
  onDomain "pyc.intFormatTotal" (pure (intFormatDefined x)) (formatOf (σ := σ) x)

/-! ## Strings -/

@[dyn_sem PyCoreEnv.strConcat] def strConcat (lhs rhs : String) : String := lhs ++ rhs
@[dyn_sem PyCoreEnv.strEq] def strEq (lhs rhs : String) : Bool := lhs == rhs

/-- Whether `v` is exactly `None`, a `bool`, an `int`, a `float` or a `str`: an immediate of the
semantics whose `==` with a `str` runs no user code. -/
def eqScalar : Value → Bool
  | .none | .bool _ | .int _ | .symHash _ | .float _ | .str _ => true
  | _ => false

@[dyn_sem PyCoreEnv.strEqual] def strEqual (v : Value) (s : String) : Sem ε E Bool := do
  unless eqScalar v do
    semanticFailure "pyc.strEqual: the value is not exactly None, a bool, an int, a float or a str"
  -- Python's `==` on these operands below CPython's recursion limit: two `str`s are equal when
  -- their characters are, and a `str` equals no `None`, `bool`, `int` or `float`, an `int` whose
  -- number the model does not know included.  So the rule reads nothing, as its declaration says.
  -- At C-depth exhaustion CPython may raise `RecursionError` where the rule answers `false`: the
  -- typed environment's approximation of the depth (`PyCoreEnv`'s module doc).
  pure (match v with | .str x => x.s == s | _ => false)

/-! ## Dicts by `str` key -/

@[dyn_sem PyCoreEnv.dictHas] def dictHas (d : DictRef) (key : String) : Sem ε E Bool :=
  runTotalFree "pyc.dictHas" #[] (do
    return (← Proto.dictFindKey d.obj (Value.ofString key)).isSome : PyM σ .calls true Bool)

/-- `d[key]`, as Python computes it. -/
def dictGetOf (d : DictRef) (key : String) : PyM σ .calls true Value :=
  Proto.getItem d.obj (Value.ofString key)

@[dyn_sem PyCoreEnv.dictGet] def dictGet (d : DictRef) (key : String) (err : Target E [Value]) :
    Sem ε E Value :=
  runRuleFree err #[] (dictGetOf d key)

@[dyn_sem PyCoreEnv.dictGetTotal] def dictGetTotal (d : DictRef) (key : String) : Sem ε E Value :=
  onDomain "pyc.dictGetTotal" (dictHas d key) (dictGetOf (σ := σ) d key)

@[dyn_sem PyCoreEnv.dictGetOr] def dictGetOr (d : DictRef) (key : String) (default : Value) :
    Sem ε E Value :=
  runTotalFree "pyc.dictGetOr" #[] (do
    return (← Proto.dictFindKey d.obj (Value.ofString key)).getD default
    : PyM σ .calls true Value)

@[dyn_sem PyCoreEnv.dictNew] def dictNew : Sem ε E DictRef :=
  DictRef.mk <$> runTotalFree "pyc.dictNew" #[] (PyPure.allocDict : PyM σ .pure true Value)

@[dyn_sem PyCoreEnv.dictSet] def dictSet (d : DictRef) (key : String) (value : Value) :
    Sem ε E Unit :=
  runTotalFree "pyc.dictSet" #[]
    (Proto.dictSetHashed (m := PyM σ .writes true) d.obj (Value.ofString key) value)

/-! ## Lists -/

/-- Whether Python indexes a sequence of `size` elements at `index`: a C `Py_ssize_t` holds
`index`, which CPython converts first and raises where it can't (`Proto.fitIndex`), and
`-size <= index < size`.  The first is not implied by the second: the semantics bounds no
list's length. -/
def indexInRange (size : Nat) (index : Int) : Bool :=
  decide (Arith.ssizeMin ≤ index ∧ index ≤ (Format.ssizeMax : Int) ∧ -(size : Int) ≤ index ∧
    index < size)

@[dyn_sem PyCoreEnv.listNew] def listNew (elems : Array Value) : Sem ε E ListRef :=
  ListRef.mk <$> runTotalFree "pyc.listNew" #[] (PyPure.allocList (m := PyM σ .pure true) elems)

@[dyn_sem PyCoreEnv.listIndexValid] def listIndexValid (list : ListRef) (index : Int) :
    Sem ε E Bool :=
  runTotalFree "pyc.listIndexValid" #[] (do
    let some (xs, _) ← PyReads.listView list.obj
      | PyPure.modelInvariant "pyc.listIndexValid: not a list"
    return indexInRange xs.size index : PyM σ .reads true Bool)

@[dyn_sem PyCoreEnv.listGet] def listGet (list : ListRef) (index : Int) (err : Target E [Value]) :
    Sem ε E Value :=
  runRuleFree err #[] (Proto.getItem (m := PyM σ .calls true) list.obj (.int index))

@[dyn_sem PyCoreEnv.listGetTotal] def listGetTotal (list : ListRef) (index : Int) : Sem ε E Value :=
  onDomain "pyc.listGetTotal" (listIndexValid list index) (Proto.getItem (m := PyM σ .calls true) list.obj (.int index))

@[dyn_sem PyCoreEnv.listSet] def listSet (list : ListRef) (index : Int) (value : Value)
    (err : Target E [Value]) : Sem ε E Unit :=
  runRuleFree err #[] (Proto.setItem (m := PyM σ .writes true) list.obj (.int index) value)

@[dyn_sem PyCoreEnv.listSetTotal] def listSetTotal (list : ListRef) (index : Int) (value : Value) :
    Sem ε E Unit :=
  onDomain "pyc.listSetTotal" (listIndexValid list index) (Proto.setItem (m := PyM σ .writes true) list.obj (.int index) value)

@[dyn_sem PyCoreEnv.listAppend] def listAppend (list : ListRef) (value : Value) : Sem ε E Unit :=
  runTotalFree "pyc.listAppend" #[] (PyWrites.listAppend (m := PyM σ .writes true) list.obj value)

@[dyn_sem PyCoreEnv.listLen] def listLen (list : ListRef) : Sem ε E Int :=
  runTotalFree "pyc.listLen" #[] (do
    match ← Contracts.len list.obj with
    | .int n => pure n
    | _ => PyPure.modelInvariant "pyc.listLen: len of a list is not an int"
    : PyM σ .calls true Int)

/-! ## Iterating a list -/

@[dyn_sem PyCoreEnv.listIter] def listIter (list : ListRef) : Sem ε E IterRef :=
  IterRef.mk <$> runTotalFree "pyc.listIter" #[] (Proto.getIter (m := PyM σ .calls true) list.obj)

@[dyn_sem PyCoreEnv.iterHasNext] def iterHasNext (iter : IterRef) : Sem ε E Bool :=
  runTotalFree "pyc.iterHasNext" #[] (do
    match ← PyReads.objView iter.obj with
    | some (.iter (.seq _ target i)) =>
      let some (xs, _) ← PyReads.listView target
        | PyPure.modelInvariant "pyc.iterHasNext: an iterator over a value that is not a list"
      return decide (i < xs.size)
    | some (.iter (.done _)) => return false
    | _ => PyPure.modelInvariant "pyc.iterHasNext: not a list iterator"
    : PyM σ .reads true Bool)

@[dyn_sem PyCoreEnv.iterNext] def iterNext (iter : IterRef) (err : Target E [Value]) :
    Sem ε E Value :=
  runRuleFree err #[] (Proto.nextOrStop (m := PyM σ .writes true) iter.obj)

@[dyn_sem PyCoreEnv.iterNextTotal] def iterNextTotal (iter : IterRef) : Sem ε E Value :=
  onDomain "pyc.iterNextTotal" (iterHasNext iter) (Proto.nextOrStop (m := PyM σ .writes true) iter.obj)

@[dyn_sem PyCoreEnv.iterExhaust] def iterExhaust (iter : IterRef) : Sem ε E Unit :=
  runTotalFree "pyc.iterExhaust" #[]
    (PyWrites.iterSet (m := PyM σ .writes true) iter.obj (.done .list_iterator))

/-! ## Tuples -/

@[dyn_sem PyCoreEnv.tupleNew] def tupleNew (elems : Array Value) : TupleRef := ⟨.tuple elems⟩

@[dyn_sem PyCoreEnv.tupleIndexValid] def tupleIndexValid (tuple : TupleRef) (index : Int) : Bool :=
  match tuple.tup with
  | .tuple xs => indexInRange xs.size index
  | _ => false

@[dyn_sem PyCoreEnv.tupleGet] def tupleGet (tuple : TupleRef) (index : Int)
    (err : Target E [Value]) : Sem ε E Value :=
  runRuleFree err #[] (Proto.getItem (m := PyM σ .calls true) tuple.tup (.int index))

@[dyn_sem PyCoreEnv.tupleGetTotal] def tupleGetTotal (tuple : TupleRef) (index : Int) :
    Sem ε E Value :=
  onDomain "pyc.tupleGetTotal" (pure (tupleIndexValid tuple index)) (Proto.getItem (m := PyM σ .calls true) tuple.tup (.int index))

/-! ## Comprehensions, exceptions and a policy -/

@[dyn_sem PyCoreEnv.listComp] def listComp (src : ListRef)
    (each : Region ε [ListAcc, Value] (Except Value Unit)) (err : Target E [Value])
    (st : Option (Value × Value)) (again : Again E (Value × Value)) : Sem ε E ListRef :=
  ListRef.mk <$> Rules.listComp src.obj each err st again

@[dyn_sem PyCoreEnv.dictComp] def dictComp (src : ListRef)
    (each : Region ε [DictAcc, Value] (Except Value Unit)) (err : Target E [Value])
    (st : Option (Value × Value)) (again : Again E (Value × Value)) : Sem ε E DictRef :=
  DictRef.mk <$> Rules.dictComp src.obj each err st again

@[dyn_sem PyCoreEnv.compFor] def compFor (src : ListRef)
    (each : Region ε [Value] (Except Value Unit)) (err : Target E [Value]) (st : Option Value)
    (again : Again E Value) : Sem ε E Unit :=
  Rules.compFor src.obj each err st again

/-- `py.compStore`'s run, its key region's string boxed as the `str` it is. -/
@[dyn_sem PyCoreEnv.compStore] def compStore (out : DictAcc)
    (key : Region ε [] (Except Value String)) (value : Region ε [] (Except Value Value))
    (err : Target E [Value]) : Sem ε E Unit :=
  runRuleFree err #[regionHandle key noValues Value.ofString, regionHandle value noValues id]
    (Proto.compStoreRun (m := PyM σ .writes true) out.obj)

@[dyn_sem PyCoreEnv.listAll] def listAll (list : ListRef)
    (body : Region ε [Value] (Except Value Bool)) (err : Target E [Value]) : Sem ε E Bool :=
  runRuleFree err #[regionHandle body oneValue .bool] (do
    let some xs ← Contracts.members? (m := PyM σ .reads true) "pyc.listAll" list.obj
      | PyPure.modelInvariant "pyc.listAll: a list reference to no list"
    Contracts.quantify "pyc.listAll" false (xs.map fun x => #[x]))

@[dyn_sem PyCoreEnv.newError] def newError (cls message : String) : Sem ε E Value :=
  runTotalFree "pyc.newError" #[] (do
    let some b := if PyCoreEnv.newErrorClasses.contains cls then PyCoreEnv.builtinNamed? cls else none
      | PyPure.modelInvariant s!"pyc.newError: {cls} is not one of its classes"
    PyPure.allocExc (.builtin b) #[Value.ofString message] #[] (← PyReads.handled)
    : PyM σ .reads true Value)

@[dyn_sem PyCoreEnv.excMatch] def excMatch (exc : Value) (cls : String) : Sem ε E Bool :=
  runTotalFree "pyc.excMatch" #[] (do
    let some b := if PyCoreEnv.excMatchClasses.contains cls then PyCoreEnv.builtinNamed? cls else none
      | PyPure.modelInvariant s!"pyc.excMatch: {cls} is not one of its classes"
    -- A class object cannot be an exception instance: CPython's type and exception layouts conflict.
    if (← Prim.modelObjOf? exc) matches some (.cls _) then return false
    Proto.excMatches exc (.builtin b) : PyM σ .reads true Bool)

/-- An instance of a class of the run is an instance object, and the class is not, by the
registered facts; a stored exception is one by its payload; any other object by its class, which
the rule reads. -/
@[dyn_sem PyCoreEnv.isInstanceObject] def isInstanceObject (v : Value) : Sem ε E Bool :=
  runTotalFree "pyc.isInstanceObject" #[] (do
    if let some k ← Prim.modelObjOf? v then return k matches .inst _
    match ← PyReads.objView v with
    | none => return false
    | some (.exc _) => return true
    | some _ => return !(← Proto.isType v) && (← Proto.builtinClass? v).isNone
    : PyM σ .reads true Bool)

@[dyn_sem PyCoreEnv.instanceClass] def instanceClass (obj : Value) : Sem ε E Value := do
  if !(← isInstanceObject obj) then
    semanticFailure "pyc.instanceClass: the value is not an instance object"
  runTotalFree "pyc.instanceClass" #[] (Prim.classOfRaw obj : PyM σ .reads true Value)

@[dyn_sem PyCoreEnv.isClass] def isClass (v : Value) : Sem ε E Bool :=
  runTotalFree "pyc.isClass" #[] (isClassObj v : PyM σ .reads true Bool)

@[dyn_sem PyCoreEnv.assert] def assert (cond : Bool) (message : String) : Sem ε E Unit :=
  if cond then pure () else semanticFailure s!"pyc.assert: {message}"

end

end StrataPython.Dyn.PyCoreRules
