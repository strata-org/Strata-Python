# The typed Python environment

`PyCoreEnv` (`StrataPython/Dyn/PyCoreEnv.lean`) is the vocabulary a typed Python module is
written in: `Py`, for `py.Value` and the specification language of contracts, with Python's
values by class, typed operations, coercions, the models' contract predicates and a policy's
obligations under `pyc`.  Its rows (`PyCoreEnv/Rows.lean`), one per operation of the closed
index `PyCoreEnv.Operation`, say what selects each operation a typed module may apply, what it
means against CPython 3.12 and where it may be applied; its executable rules
(`PyCoreEnv/Rules.lean`, the table `PyCoreSem` of `PyCoreEnv/Table.lean`) run a typed module on
the Python semantics' machine; and `PyCoreEnv.Checked.check` (`PyCoreEnv/Typed.lean`) checks that
a module over it is typed and that its helpers may be helpers.
`StrataPythonTest/Dyn/PyCoreEnvTest.lean` checks the rows (`PyCoreEnvCheck.lean` beside it),
`StrataPythonTestExtra/PyCoreEnvFilesTest.lean` the ledger below and the check on the two modules
here, and `StrataPythonTestExtra/PyCoreRulesTest.lean` runs the rules where CPython does something
particular.

`poisoned.pycore.dyn` is a module over `PyCoreEnv` that is not typed, with one site per way of
not being typed in each function and ghost, or a comprehension that breaks its shape, each of
which `Checked.check` must refuse;
`typed.pycore.dyn` holds, for each of them, a twin of the same name with that site made typed,
which it must accept, and the functions its helper cases designate.  They hold no comments,
since the reader drops them and the test checks that each file prints back as written.

## The operations, by kind

What each operation a typed module may apply is, against CPython 3.12 (`PyCoreEnv.lean` states
each meaning; `PyCoreEnv/Rules.lean` runs it as the Python semantics' own computation on the
operands boxed).  The table is `PyCoreEnv.Rows.ledger`, one line per run of rows of one
meaning (`PyCoreEnv/Rows.lean`), and `StrataPythonTestExtra/PyCoreEnvFilesTest.lean` checks it is:

- **exact**: CPython's operation on its operands, wherever its types admit them, below
  CPython's recursion limits;
- **named approximation**: CPython's operation under a premise its types do not carry, named
  here; outside it the specialiser must not select the operation;
- **model call**: what a model's contract says, or a call of a model;
- **policy check**: an obligation of a policy, or a helper's coverage.

One approximation holds of every row: the typed environment does not count the recursion depth
as the Python semantics does.  Past CPython's limits, where CPython raises `RecursionError`, a
typed operation or a call between a typed module's functions may still give its result.

| Operation | Kind | Premise or note |
|---|---|---|
| `py.intLit`, `py.strLit`, `py.boolLit`, `py.noneLit` | exact | injections of registers, and `None` |
| `pyc.listVal`, `pyc.dictVal`, `pyc.tupleVal` | exact | the same object |
| `pyc.typeIs` | exact | a class name designates a builtin class or a model's class object |
| `pyc.asInt`, `pyc.asStr`, `pyc.asBool`, `pyc.asList`, `pyc.asTuple` | exact | a fault off the class (and, for a tuple, off its length): where a fact enters |
| `pyc.asDict` | named approximation | every key an exact `str` (the models keep it) |
| `pyc.not`, `pyc.intEq`, `pyc.intLt`, `pyc.intLe`, `pyc.intGt`, `pyc.intGe`, `pyc.intAdd` | exact |  |
| `pyc.intMod`, `pyc.intModTotal`, `pyc.intModDefined` | exact | signed remainder |
| `pyc.intFormat`, `pyc.intFormatTotal`, `pyc.intFormatDefined` | named approximation | the default limit of 4,300 digits |
| `pyc.strConcat`, `pyc.strEq` | exact | code points, no normalisation |
| `pyc.strEqual` | named approximation | the value one of `NoneType`, `bool`, `int`, `float`, `str`, as the database gives it: a class bound |
| `pyc.dictHas`, `pyc.dictGet`, `pyc.dictGetTotal`, `pyc.dictGetOr`, `pyc.dictSet` | named approximation | the `str`-key slice of a typed dict |
| `pyc.dictNew`, `pyc.listNew`, `pyc.listAppend`, `pyc.listLen`, `pyc.listIter` | exact |  |
| `pyc.listIndexValid`, `pyc.listGet`, `pyc.listGetTotal`, `pyc.listSet`, `pyc.listSetTotal` | exact | an index outside C's `Py_ssize_t` raises `IndexError` with CPython's other message; Core models only the exception's class |
| `pyc.tupleIndexValid`, `pyc.tupleGet`, `pyc.tupleGetTotal` | exact | as the list's |
| `pyc.tupleNew` | named approximation | an empty tuple's identity unspecified |
| `pyc.iterHasNext`, `pyc.iterNext`, `pyc.iterNextTotal`, `pyc.iterExhaust` | exact | a failed `next` exhausts for good |
| `pyc.listComp`, `pyc.dictComp`, `pyc.compFor`, `py.compIf`, `py.compAppend`, `pyc.compStore` | exact |  |
| `pyc.newError` | exact | for the builtin exception classes `Exception`, `ArithmeticError`, `LookupError`, `TypeError`, `ValueError`, `KeyError`, `IndexError`, `ZeroDivisionError`, `RuntimeError` |
| `pyc.excMatch` | named approximation | only for the builtin classes `BaseException`, `Exception`, `ArithmeticError`, `LookupError`, `TypeError`, `ValueError`, `KeyError`, `IndexError`, `ZeroDivisionError`, `RuntimeError`, `StopIteration`; any other is refused |
| `py.pushExcInfo`, `py.popExcept`, `py.pushPending` | exact |  |
| `py.completionNormal`, `py.completionReturn`, `py.completionRaise`, `py.completionBreak`, `py.completionContinue`, `py.Completion.case` | exact | built and dispatched by tag, not by class |
| `pyc.isInstanceObject`, `pyc.instanceClass`, `pyc.isClass` | model call | the models' predicates, also in bodies |
| `pyc.isFresh`, `pyc.isInitialClass` | model call | contracts only |
| `py.strIsOneOf` | exact | exactly a `str` with a literal's characters: stricter than `==`, for a contract |
| `pyc.listAll` | exact | the contract quantifier over a list's elements (every element, no short-circuit); for a contract |
| `base.callCode` | model call | of an extern function: the model's contract and frame |
| `pyc.assert` | policy check | a policy's obligation, and a helper's excluded arm |
