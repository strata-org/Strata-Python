# StrataPython

Python language support for Strata. This package translates Python programs into Strata's intermediate representations (Core, Laurel) for formal verification.

## Building

```bash
lake build
```

This builds the default targets: among them the `StrataPython` library, the `StrataPythonSem`
library (the Python semantics and its proofs, which `StrataPython` doesn't import), the
compile-time tests (`StrataPythonTest`, `StrataDynTest`) and the executables that `lake test`
runs. `lake build StrataPython StrataPythonSem` builds only the two libraries.

## Package Purpose

StrataPython provides:

- **Python AST** - Types generated from the Python dialect DDM definition
- **Python-to-Laurel translation** - Translation through the Laurel IR (higher-level, supports dispatch and overloads).
- **Python-to-Core translation** - *Deprecated.* Direct translation from Python to Core IR, kept for `pyInterpret` and `pyAnalyzeToGoto`; new features should target the Laurel path
- **PySpec pipeline** - Reads Python type specifications (`.pyspec.st.ion`) and generates Laurel declarations for verification
- **Regex support** - Translates Python regular expressions to Core SMT assertions
- **Overload resolution** - Identifies and resolves dispatch-based service overloads

## Modeled postconditions: `@ensures` vs `@admit`

PySpec declarations model external APIs; they do not contain implementations
that Strata can execute and verify. An `@ensures` contract claims a property
that should be *verified* against an implementation, so Strata currently
rejects modeled `@ensures` contracts with a fatal `unsupportedPostcondition`
diagnostic rather than silently assuming an unverified predicate at call
sites.

Verification of real code still depends on assumptions about code that will
not or cannot be verified (e.g. standard library models). Those assumptions
are supported — they just have to be acknowledged explicitly with `@admit`:

```python
@admit(lambda result: result >= 0)
def modeled_value() -> int:
    ...
```

An `@admit` postcondition becomes a free (assume-only) postcondition of the
generated bodiless procedure: an unverified modeling assumption the
verification depends on, like the trusted return-type assumption.

Because the `@ensures` diagnostic is fatal, loading any PySpec module that
contains a modeled `@ensures` aborts the analysis, even when the analyzed code
never calls the affected procedure. This loud failure prevents Strata from
silently weakening a user-authored contract; switching the contract to
`@admit` restores the assumption while making its unverified status explicit.

The split is by whether there is a body to verify: `@ensures` is a claim to
*verify* against an implementation, `@admit` is the acknowledged, unverified
assumption for bodyless declarations. PySpec declarations are bodyless models,
so `@ensures` is rejected there and `@admit` is the supported form — the same
division as Dafny's verified `ensures` versus `{:extern}` declarations, whose
postconditions must be acknowledged with `{:axiom}`.

## Rejection over silent mistranslation

Spec constructs the dictionary map model cannot express are rejected with
fatal diagnostics rather than lowered approximately: dict quantifiers over
non-string keys ("dict quantifier requires str keys") and `**kwargs` without
`Unpack[TypedDict]` (`kwargsExpansionError`, which would otherwise silently
drop any `@requires` mentioning it). On the Laurel path, a return
annotation's dict schema is likewise never assumed at call sites, only the
coarse type tag is; schema claims require `@admit`, same as `@ensures`. The
Dyn path assumes the schema of a PySpec model's return type at call sites,
without an `@admit`. This is a trusted assumption, which `docs/PythonToDyn.md`
§12.9 (*Return schemas*) states.

Diagnostic strings are not a stable interface; consumers classify runs by
exit code and the `RESULT:`/`DETAIL:` lines. Known completeness limitation
(not a soundness risk): a fully-havoced `Any` hitting a caller-side map
schema quantifier can verify as UNKNOWN.

## Dependencies

- `Strata` (parent package) - Core IR, Laurel IR, verification infrastructure, SMT backend
- `StrataDDM` (transitive via Strata) - Dialect Definition Mechanism, Ion format

## File Structure

The package is the repository root:

```
.
├── StrataPython.lean              # Public API (readPythonIon, pySpecsDir, pyTranslateLaurel, etc.)
├── StrataPython/
│   ├── Cli.lean                   # Shared CLI helpers for the Scripts/ executables
│   ├── PythonDialect.lean         # DDM dialect definition + generated types (expr, stmt, etc.)
│   ├── PythonIdent.lean           # Module-qualified Python identifiers
│   ├── ReadPython.lean            # Read Python AST from Ion format
│   ├── PythonToCore.lean          # Direct Python → Core translation
│   ├── PythonToLaurel.lean        # Python → Laurel translation (main pipeline)
│   ├── PySpecPipeline.lean        # PySpec reading, overload resolution, Laurel construction
│   ├── PyFactory.lean             # Core expression factory with regex support
│   ├── CorePrelude.lean           # Python Core runtime prelude
│   ├── PythonLaurelCorePrelude.lean  # Laurel-translated runtime prelude
│   ├── PythonRuntimeLaurelPart.lean  # Runtime support as Laurel declarations
│   ├── PythonLaurelTypedExpr.lean    # Type-tagged Laurel expression builders
│   ├── FunctionSignatures.lean    # Function signature types for Core translation
│   ├── OverloadTable.lean         # Overload dispatch table
│   ├── Specs.lean                 # PySpec file reading, module discovery, translation
│   ├── Specs/
│   │   ├── DDM.lean               # PySpec DDM dialect and serialization
│   │   ├── Decls.lean             # PySpec type declarations (SpecType, FunctionDecl, etc.)
│   │   ├── IdentifyOverloads.lean # AST walker for overload resolution
│   │   ├── MessageKind.lean       # Pipeline message classification
│   │   └── ToLaurel.lean          # PySpec → Laurel translation
│   ├── Regex/
│   │   ├── ReParser.lean          # Python regex parser
│   │   └── ReToCore.lean          # Regex → Core SMT translation
│   ├── Dyn/                       # Python on Dyn: environment, builder, scopes, translator
│   └── Pipeline/
│       └── PyAnalyzeLaurel.lean   # Full analysis pipeline (Python → Laurel → Core → SMT)
├── StrataDyn/                     # Dyn, a typed SSA IR (independent of StrataPython)
├── StrataDynTest/                 # Dyn core tests
├── Scripts/                       # Executable entry points (pyInterpret, pyAnalyzeLaurel, etc.)
├── Python/
│   ├── pyhard/                    # pyhard.py: the loop-invariant markers that programs import
│   └── strata-python/             # Python tooling package (Ion reader, dialect generator)
├── StrataPythonTest/              # Compile-time tests (built with lake build)
├── StrataPythonTestExtra/         # Runtime tests (run with lake test, require Python)
├── StrataPythonFrontEndTestMain.lean # Test driver (`lake test`) for StrataPythonTestExtra
├── docs/                          # Dyn reference, Python-to-Dyn spec, Dyn guide (dyn/)
├── AGENTS.md                      # Guide for AI agents working in this package
├── lakefile.toml
├── lean-toolchain
└── lake-manifest.json
```

## Dyn

Dyn is a typed SSA intermediate representation in Lean, whose types and instructions are
declared by a layered environment. It is split across two directories:

| Directory | Contents | Tests |
|---|---|---|
| `StrataDyn/` | The core IR, builder, environment DSL, well-formedness checker, the printer and reader of its text form; in `StrataDyn/Core/` the translation of Dyn types to Core types and the Core-shaped target environment a policy generates; in `StrataDyn/Lower/` the conversion of a module in Core's form into a Core program, its run on Core's interpreter and the comparison of the verifier's outcomes with an inventory of sites, `docs/Dyn.md` §9 (namespace `Strata.Dyn`). Imports nothing from StrataPython | `StrataDynTest/`; `StrataPythonTestExtra/DynReadTest.lean` reads every translator golden back and puts it in canonical form, and `DynRefToRegTest.lean` runs ref-to-reg on each |
| `StrataPython/Dyn/` | Python on Dyn: the Python environment (`Env.lean`), the emission helpers (`Build.lean`), name resolution (`Scope.lean`), the declared shapes of classes (`Shape.lean`), the shape check of comprehensions (`CompShape.lean`), the check that comprehensions change no object but their own results (`CompEffects.lean`), the index of a function's definitions, constants and uses (`FuncIndex.lean`), the inlining of a script's helper functions into `main` (`Inline.lean`), with the copy of a function's body into a call site and its inverse (`Splice.lean`) and the structural equality that checks the inverse (`Same.lean`), the size lemmas and tactic that the termination proofs of name resolution and the translator share (`Termination.lean`), the translator (`Translate.lean`) and properties of it (`TranslateProps.lean`), Python's canonical form (`Canonical.lean`) and the `pydyn` commands (`Cli.lean`) | `StrataPythonTest/Dyn/`; `StrataPythonTestExtra/DynTranslateTest.lean` and `PyScopeTest.lean` run the translator and the scope pass over the programs in `StrataPythonTest/Dyn/dyn_tests/`, listed in `StrataPythonTest/Dyn/dyn_tests.txt`; `DynCanonicalTest.lean` checks the canonical form of the six example programs `g01` to `g06`, each of which exercises some properties of the canonical form; `DynInlineTest.lean` runs the inlining stage and the comprehension-effects check over the programs in `StrataPythonTest/Dyn/inline/`, and `DynInlineDiffTest.lean` runs each program whose helpers are inlined, and the demo scripts' answer scenarios, on Dyn's machine before and after the stage |
| `StrataPython/Dyn/PyCoreEnv/` | The typed Python environment `PyCoreEnv` (`PyCoreEnv.lean`), what a typed module is written in: the closed index of the operations a typed module may apply, each with a row saying what selects it, what it means against CPython 3.12 and where it may be applied (`Rows.lean`), the checked typed module with its helpers (`Typed.lean`), and the operations' executable rules over the Python semantics' world (`Rules.lean`), whose table `PyCoreSem` (`Table.lean`) and its certificate, which bounds its non-pure typed rules and the inherited rules used by typed bodies at `writes` (`TableCert.lean`), are in the library `StrataPythonSem`; `docs/PythonToDyn.md` §14 describes it | `StrataPythonTest/Dyn/PyCoreEnvTest.lean` checks the rows against the declarations and against each other (`PyCoreEnvCheck.lean`); `PyCoreEnvCertTest.lean` names the certificate's theorems; `StrataPythonTestExtra/PyCoreEnvFilesTest.lean` checks the ledger of the operations in `StrataPythonTest/Dyn/pycore_env/README.md` and the typed-module check on the modules there; `PyCoreRulesTest.lean` runs the rules where CPython does something particular |
| `StrataPython/Dyn/Sem/` | The Python semantics, the library `StrataPythonSem`: a rule for each `py.*` operation (`Rules/`, over the protocols of `Proto/`), the world they run on, and the proofs that each rule stays within its effect and keeps its certificate; `docs/PythonToDyn.md` §13 describes it | `StrataPythonTest/Dyn/Sem/`; `StrataPythonTestExtra/SemDiffTest.lean` compares `pydyn run` with CPython 3.12 on the corpus and the test programs, and `SemScaleTest.lean` and `SemLoopsTest.lean` check how its cost grows |

[`docs/Dyn.md`](./docs/Dyn.md) is the Dyn reference, and
[`docs/PythonToDyn.md`](./docs/PythonToDyn.md) specifies how Python lowers to it.
[`docs/dyn/`](./docs/dyn/README.md) is "Introduction to Dyn", a guide for anyone
writing a new front end, built as its own Verso project.

`lake exe pydyn dyn FILE` prints the diagnostics and the Dyn module for `FILE`, a
`.py` file (parsed with `python -m strata_python.gen`; `PYTHON` selects the interpreter) or a
Python Ion file. `lake exe pydyn canonical FILE` prints the same, with every function put in
canonical form (see "Canonical form" in `docs/Dyn.md`). If a function cannot be put in that
form, the command prints a comment that says why, and then the module as translated.
`lake exe pydyn read FILE` reads a printed Dyn module, such as a translator golden, and
prints it again. All three print constants folded into their uses, or with `--full` each on its
own line. `lake exe pydyn features FILE` prints the Python features a Python Ion file uses.
`lake exe pydyn run FILE` runs a `.py` file with the Python semantics and prints its trace: its
output, its outcome and its globals, or the gap where the semantics stops (`docs/PythonToDyn.md`
§13.1). `lake exe pydyn verify-core FILE`, a debugging aid, runs Strata's verifier on a Core
program and compares its outcomes with an inventory of the program's sites (`docs/Dyn.md` §9).
`pydyn --help` lists the subcommands.

## Spec quantifiers

Within a PySpec function body, each supported `assert P` contributes the formula
`P` to the function's generated preconditions; the imperative `assert` itself is
not part of the logical expression. PySpec expressions may quantify over lists
and dictionaries using `all()` and `any()`:

- **Universal** — `all(P(x) for x in xs)` lowers to `∀`.
- **Existential** — `any(P(x) for x in xs)` lowers to `∃`.

Supported collection forms (the iterable's static type determines the domain):

| Syntax | Domain |
|--------|--------|
| `for x in xs` | List elements |
| `for k in d` or `for k in d.keys()` | Dict string keys |
| `for v in d.values()` | Dict values (via `d[k]` lookup) |
| `for k, v in d.items()` | Dict key-value pairs |

Statement-form universal quantifiers (`for ...: assert ...`) remain supported
for compatibility with generated PySpecs; `assert all(...)` is preferred for
new specifications. List domains currently bind only the element, not its index,
so a quantified assertion message cannot identify the failing index.

An optional `if` guard filters the quantification:
`assert all(len(k) >= 1 for k in Keys if k != sentinel)` lowers to
`∀ k. membership(k) ⟹ (k ≠ sentinel ⟹ len(k) ≥ 1)`.

**Caveat: an `any(...)` (∃) precondition can be refuted but never proven.**
The encoding uses collection membership as the SMT trigger. In goal position
triggers do not synthesize a witness, so a *genuinely satisfied* existential
verifies as `unknown` — not `✔️` — while a *false* one is refuted. An `any(...)`
precondition therefore only flags the case where no element can satisfy it; it
is a bug-finding signal, not a guarantee the verifier can discharge. Do not
write an `any(...)` precondition expecting callers that satisfy it to verify
green.

If you need a guarantee callers can discharge, state it universally or
structurally instead. For non-emptiness, require `len(xs) >= 1`. Where the
witness matters, take it as a parameter and assert a property of it directly —
`assert Needle in Keys` is a membership check the solver can prove, unlike
`assert any(k == Needle for k in Keys)`, which expresses the same requirement
existentially and therefore cannot be.

## Signature order: module ghosts are emitted first

Module-scope `ghost(...)` declarations are always emitted before all other
signatures, regardless of source position, so a contract can forward-reference
a ghost declared later in the file. Consumers should bucket signatures by kind
rather than rely on array order.

## Testing

### Compile-time tests (no Python required)

```bash
lake build StrataPythonTest
```

### Runtime tests (require the `strata` Python packages installed)

```bash
PYTHON=python lake test
```

The runtime tests require both the `strata-base` package (from the parent
Strata repository) and the in-repo `strata-python` package:

```bash
pip install <StrataDDM-repo>/Python/strata
pip install ./Python/strata-python
```

### Regex differential tests

`StrataPythonTestExtra/RegexDiffTest.lean` compares Strata's SMT regex backend
against Python's `re` on the corpus in `StrataPythonTest/Regex/corpus.tsv`. It is
one of the runtime tests above and has the same requirements. To run only it:

```bash
PYTHON=python lake test -- RegexDiffTest
```

## Key Namespaces

| Namespace | Contents |
|-----------|----------|
| `StrataPython` | Public API, generated AST types (expr, stmt, etc.), Core translation |
| `StrataPython.ToLaurel` | Python-to-Laurel translation internals |
| `StrataPython.Specs` | PySpec reading, translation, module discovery |
| `StrataPython.Specs.ToLaurel` | PySpec-to-Laurel declaration generation |
| `StrataPython.Specs.IdentifyOverloads` | Overload resolution AST walker |
| `StrataPython.Laurel` | Type-tagged Laurel expression builders |
| `StrataPython.Pipeline` | Full pyAnalyzeLaurel pipeline |
| `Strata.Dyn` | The Dyn IR (`StrataDyn/`) |
| `StrataPython.Dyn` | Python on Dyn (`PyScope`, `PyBuild`, `PyTranslate`) |
| `StrataPython.Dyn.Sem` | The Python semantics (`StrataPython/Dyn/Sem/`) |
| `StrataPython.Dyn.PyCoreEnv` | The typed Python environment, its rows and their check, and typed modules (`StrataPython/Dyn/PyCoreEnv.lean`, `PyCoreEnv/`) |
| `StrataPython.Dyn.PyCoreRules` | The typed operations' executable rules (`PyCoreEnv/Rules.lean`) |
