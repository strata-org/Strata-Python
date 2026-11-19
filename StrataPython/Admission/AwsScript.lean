/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataPython.Admission.Basic

/-! # Admission rules for scripts that call AWS through `call_boto3`

A script that calls AWS only through `call_boto3`, a function that the program running the script
provides, reaches PyHard after a call rewrite: each `call_boto3(service_name=…, operation_name=…,
…)` call becomes a call of a function of a PySpec model of that operation, which the rewrite
imports. The rules below check the rewritten tree, next to `Admission.check`, and apply only to such
scripts:

- `call-boto3-reference`: the identifier `call_boto3` appears nowhere, so no code reads, calls or
  rebinds the function that the program running the script provides;
- `aws-sdk-import`: no import names `boto3` or `botocore`;
- `script-shape`: the module body is imports, then top-level defs with distinct names, then the bare
  call `main()`. One def is `def main():` with no parameters, defaults, decorators, type parameters
  or return annotation, and the identifier `main` appears nowhere else. The others
  are helpers. A helper takes only plain positional parameters, without annotations, defaults,
  decorators or type parameters. It holds no def, class, lambda, generator expression, type alias,
  annotated assignment or loop. Its name doesn't start and end with `__`, and appears only at its
  def and as the callee of one call in `main`, with exactly its positional arguments, none starred,
  and no keywords, outside any def, lambda, generator expression, class, type alias or annotated
  assignment inside `main`. No `yield`, `yield from` or `await` appears, so `main` and the helpers
  are plain functions;
- `literal-attribute-name`: `getattr`, `hasattr` and `setattr` appear only as callees, with a str
  constant as the attribute's name, and `delattr` doesn't appear, so that no attribute is read or
  written by a name that the script computes;
- `output-channel`: no name is a builtin that writes output or exits with a message (`print`,
  `SystemExit` and the others of `outputNames`), so that the script writes output only through the
  functions of its task model. This holds on four conditions. First, verification proves that no
  exception escapes `main`. Second, `Admission.check` rejects the other ways to write output (e.g.
  `sys.stdout`, `sys.stderr`, `logging` and `warnings`). Third, the program that runs the script
  ignores warnings (CPython writes a warning to stderr, e.g. for `~` on a bool). Fourth, the only
  models are the task model and the AWS models, because a model of another module may stand for
  code that writes output. Neither check can establish the third and the fourth condition. In
  PyHard, the program that runs the script ignores every warning while it compiles and runs the
  script. The verify command will give the checks only the models that the runtime lists: its task
  models and the module of AWS models that the call rewrite imports. The runtime is a folder of
  files that PyHard pins by their sha256: the task models, the AWS data from which PyHard generates
  the AWS models, and a manifest that lists them.

Each rule reads only the AST. The rules rest on `Admission.check` for the other ways to reach a
module's names, e.g. `globals()`, `vars()`, `__globals__` or `sys.modules`, which it rejects.

The rules also rest on the call rewrite for one fact: the script itself doesn't import the AWS
models, so every import of them in the tree is the rewrite's own. The AWS models exist only for
verification. If the script imported them itself, the import would fail when the script runs, but
PyHard would verify the script as if the import worked. Neither `Admission.check`, which admits an
import of any model module, nor `aws-sdk-import` can tell the rewrite's import from one that the
script wrote. PyHard's call rewrite gives the fact: the AWS models' module is named `_pyhard_aws`,
and the rewrite refuses an original script with any identifier that starts with `_pyhard_`, import
paths and aliases included. It inserts its own import only when it rewrites a call. A caller that
checks a tree that another tool rewrote must establish the same fact itself.
-/

namespace StrataPython.Admission.AwsScript

open StrataDDM (SourceRange)
open StrataPython (stmt expr)
open StrataPython.AstWalk (nodeIdentifiers identifiers)

@[expose] public section

/-- A rule for scripts that call AWS through `call_boto3`. -/
inductive Rule where
  /-- A use of the identifier `call_boto3`. -/
  | callBoto3Reference
  /-- An import that names `boto3` or `botocore`. -/
  | awsSdkImport
  /-- A module body other than imports, defs (`def main():` and helpers) and the call `main()`, a
  use of `main` or of a helper other than the rules allow, or a `yield`, `yield from` or `await`. -/
  | scriptShape
  /-- `getattr`, `hasattr` or `setattr` other than as a callee with a str constant name, or
  `delattr`. -/
  | literalAttributeName
  /-- A name of a builtin that writes output or exits with a message. -/
  | outputChannel
  deriving DecidableEq, Repr, Inhabited

/-- The rule's ID in diagnostics and tests. -/
def Rule.id : Rule → String
  | .callBoto3Reference => "call-boto3-reference"
  | .awsSdkImport => "aws-sdk-import"
  | .scriptShape => "script-shape"
  | .literalAttributeName => "literal-attribute-name"
  | .outputChannel => "output-channel"

/-- A rejected construct of a script. -/
structure Rejection where
  rule : Rule
  message : String
  range : SourceRange
  deriving Repr, Inhabited

/-- The function that the program running the script provides, and through which the script calls
AWS. -/
def runtimeName : String := "call_boto3"

/-- The modules of the AWS SDK for Python. -/
def sdkModules : List String := ["boto3", "botocore"]

/-- The name of the script's function, which its last statement calls. -/
def entryName : String := "main"

/-! ## `call-boto3-reference` -/

/-- The rejections of the identifiers `ids` that are `call_boto3`. -/
def runtimeNameRejections (ids : Array (String × SourceRange)) : Array Rejection :=
  ids.filterMap fun (x, r) =>
    if x == runtimeName then
      some { rule := .callBoto3Reference, range := r,
             message := "call_boto3 left after the call rewrite: the script would reach the function that the run time binds" }
    else none

/-! ## `aws-sdk-import` -/

/-- The rejections of the imports among `ns` that name `boto3` or `botocore`, as a module or as an
imported name, at any segment of a dotted name. -/
def sdkImportRejections (ns : Array Node) : Array Rejection :=
  ns.filterMap fun n => match n with
    | .stmt (.Import r _) | .stmt (.ImportFrom r ..) =>
      if ((nodeIdentifiers n).flatMap fun (x, _) => (x.splitOn ".").toArray).any sdkModules.contains then
        some { rule := .awsSdkImport, range := r,
               message := "an import of boto3 or botocore: a script calls AWS only through call_boto3" }
      else none
    | _ => none

/-! ## `script-shape` -/

/-- The range of node `n`. -/
def nodeRange : Node → SourceRange
  | .stmt s => s.ann
  | .expr e => e.ann

/-- Whether `s` is an import. -/
def isImport : stmt SourceRange → Bool
  | .Import .. | .ImportFrom .. => true
  | _ => false

/-- Whether `s` is a function def (not an `async def`). -/
def isFunctionDef : stmt SourceRange → Bool
  | .FunctionDef .. => true
  | _ => false

/-- Whether `s` defines a function named `main`. -/
def isMainDef : stmt SourceRange → Bool
  | .FunctionDef _ n .. => n.val == entryName
  | _ => false

/-- Whether `s` is `def main():` with no parameters, defaults, decorators, type parameters or
return annotation. A return annotation is evaluated when the def runs, before `main` does, so it
could raise outside `main`; and the inlining stage (`StrataPython/Dyn/Inline.lean`) refuses a `main`
with annotations, so `-> None` is rejected too. -/
def isEntryDef : stmt SourceRange → Bool
  | .FunctionDef _ n (.mk_arguments _ posonly plain vararg kwonly kwDefaults kwarg defaults) _
      decos ret _ tps =>
    n.val == entryName && posonly.val.isEmpty && plain.val.isEmpty && vararg.val.isNone &&
      kwonly.val.isEmpty && kwDefaults.val.isEmpty && kwarg.val.isNone && defaults.val.isEmpty &&
      decos.val.isEmpty && tps.val.isEmpty && ret.val.isNone
  | _ => false

/-- Whether `s` is the bare call `main()`. -/
def isEntryCall : stmt SourceRange → Bool
  | .Expr _ (.Call _ (.Name _ n _) args kws) => n.val == entryName && args.val.isEmpty && kws.val.isEmpty
  | _ => false

/-- The number of imports that start `stmts`. -/
def leadingImports (stmts : Array (stmt SourceRange)) : Nat :=
  (stmts.toList.takeWhile isImport).length

/-- Whether `x` starts and ends with two underscores, as a dunder name does (`__` included). -/
def isDunder (x : String) : Bool :=
  x.startsWith "__" && x.endsWith "__"

/-- What is wrong with the def `s` of a helper, a top-level function other than `main`, if
anything. A helper's name isn't a dunder name, and it takes only plain positional parameters,
without annotations: no positional-only parameter, `*args`, keyword-only parameter, `**kwargs`,
default, decorator, type parameter or return annotation. A decorator, a default or an annotation
runs when the def runs, before `main` does. -/
def helperDefProblem : stmt SourceRange → Option String
  | .FunctionDef _ n (.mk_arguments _ posonly plain vararg kwonly kwDefaults kwarg defaults) _
      decos ret _ tps =>
    if isDunder n.val then
      some s!"a helper named {n.val}: a helper's name isn't a dunder name"
    else if !(posonly.val.isEmpty && vararg.val.isNone && kwonly.val.isEmpty &&
        kwDefaults.val.isEmpty && kwarg.val.isNone && defaults.val.isEmpty) then
      some "a helper with a positional-only, *args, keyword-only or **kwargs parameter, or a default: a helper takes only plain positional parameters"
    else if !(decos.val.isEmpty && tps.val.isEmpty) then
      some "a helper with a decorator or type parameters"
    else if ret.val.isSome || plain.val.any (fun | .mk_arg _ _ a _ => a.val.isSome) then
      some "a helper with an annotation: a helper's parameters and result have none"
    else none
  | _ => some "a statement other than a def"

/-- What is wrong with statement `s` at index `i` of a module body of `n` statements whose first `k`
are imports, if anything: between the imports and the last statement come only defs, `main`'s by
`isEntryDef` and the helpers' by `helperDefProblem`, and the last statement is the call
`main()`. -/
def shapeProblem (k n i : Nat) (s : stmt SourceRange) : Option String :=
  if i < k then none
  else if i + 1 = n then
    if isEntryCall s then none else some "a last statement other than the call main()"
  else if isMainDef s then
    if isEntryDef s then none
    else some "main with parameters, defaults, decorators, type parameters or a return annotation"
  else match s with
    | .FunctionDef .. => helperDefProblem s
    | _ => some "a statement other than a def between the imports and the last statement, the call main()"

/-- The rejections of the statements of `stmts` that break the layout: imports, then defs, then the
call `main()`. -/
def layoutRejections (stmts : Array (stmt SourceRange)) : Array Rejection :=
  let k := leadingImports stmts
  let n := stmts.size
  let rej (r : SourceRange) (message : String) : Rejection := { rule := .scriptShape, range := r, message }
  let each := stmts.zipIdx.filterMap fun (s, i) => (shapeProblem k n i s).map (rej s.ann)
  let missing :=
    if k + 2 ≤ n then #[]
    else #[rej (((stmts[n - 1]?).map (·.ann)).getD SourceRange.none)
      "the script must end with its defs, def main() among them, and then the call main()"]
  each ++ missing

/-- Whether `s` is a str constant on its own, as a docstring is. -/
def isDocstring : stmt SourceRange → Bool
  | .Expr _ e => (strLit? e).isSome
  | _ => false

/-- The rejections of the statements of `stmts` that break the shape: `layoutRejections`, and a
module docstring. The stages after admission will rely on a module body of exactly the imports, the
defs and the call `main()`, so a docstring is rejected too. It gets one rejection, and
`layoutRejections` checks the statements after it as if it weren't there, so that the imports after
it aren't blamed. -/
def shapeRejections (stmts : Array (stmt SourceRange)) : Array Rejection :=
  match stmts[0]? with
  | some s =>
    if isDocstring s then
      #[{ rule := .scriptShape, range := s.ann,
          message := "a module docstring: a script starts with its imports; write the text as a comment" }] ++
        layoutRejections (stmts.extract 1)
    else layoutRejections stmts
  | none => layoutRejections stmts

/-- The defs of `stmts`: the statements between the leading imports and the last statement. -/
def defs (stmts : Array (stmt SourceRange)) : Array (stmt SourceRange) :=
  stmts.extract (leadingImports stmts) (stmts.size - 1)

/-- The name of a def, with the def's range. -/
def defName? : stmt SourceRange → Option (String × SourceRange)
  | .FunctionDef a n .. => some (n.val, a)
  | _ => none

/-- The entries of `xs` whose name an earlier entry, or `seen`, has, in order. -/
def repeats : List (String × SourceRange) → Std.HashSet String → List (String × SourceRange)
  | [], _ => []
  | (x, r) :: rest, seen =>
    if seen.contains x then (x, r) :: repeats rest seen else repeats rest (seen.insert x)

/-- The names of the defs of `stmts`, in order. -/
def defNames (stmts : Array (stmt SourceRange)) : Array (String × SourceRange) :=
  (defs stmts).filterMap defName?

/-- The rejections of a def whose name an earlier def has, and of a script whose defs hold no
def of `main`. -/
def defNameRejections (stmts : Array (stmt SourceRange)) : Array Rejection :=
  let rej (r : SourceRange) (message : String) : Rejection := { rule := .scriptShape, range := r, message }
  let dups := (repeats (defNames stmts).toList {}).toArray.map fun (x, r) =>
    rej r s!"a second def of {x}: each function is bound once"
  let noMain :=
    if leadingImports stmts + 2 ≤ stmts.size && !(defNames stmts).any (·.1 == entryName) then
      #[rej ((stmts.back?.map (·.ann)).getD SourceRange.none)
        "no def main() between the imports and the last statement"]
    else #[]
  dups ++ noMain

/-- The identifiers of a function definition `s` other than its name: those of its parameters,
type parameters, decorators, annotations and body. `identifiers` lists the def's own identifiers
first, and among them its name first. -/
def identifiersButName (s : stmt SourceRange) : Array (String × SourceRange) :=
  (identifiers #[s]).extract 1

/-- The identifiers of `stmts` other than the names of the defs of `main` among the defs and the
callee of the last statement's call `main()`. -/
def otherIdentifiers (stmts : Array (stmt SourceRange)) : Array (String × SourceRange) :=
  let k := leadingImports stmts
  let n := stmts.size
  stmts.zipIdx.flatMap fun (s, i) =>
    if k ≤ i && i + 1 < n && isMainDef s then identifiersButName s
    else if i + 1 == n && k < i && isEntryCall s then #[]
    else identifiers #[s]

/-- The rejections of the uses of `main` other than its def and the final call. -/
def mainUseRejections (stmts : Array (stmt SourceRange)) : Array Rejection :=
  (otherIdentifiers stmts).filterMap fun (x, r) =>
    if x == entryName then
      some { rule := .scriptShape, range := r,
             message := "main used other than by its def and by the last statement's call main()" }
    else none

/-- The rejections of the `yield`, `yield from` and `await` expressions among `ns`. -/
def suspendRejections (ns : Array Node) : Array Rejection :=
  ns.filterMap fun
    | .expr (.Yield r _) | .expr (.YieldFrom r _) | .expr (.Await r _) =>
      some { rule := .scriptShape, range := r,
             message := "yield, yield from or await: main and the helpers must be plain functions" }
    | _ => none

/-! ### Helpers

The inlining stage (`StrataPython/Dyn/Inline.lean`) inlines each helper into `main`, at its one
call. It works on the IR after ref-to-reg, where a helper's global reads stay explicit loads and the
copy's values get fresh ids, so no name in a helper's copy can refer to a local of `main`, and these
rules needn't forbid a helper to use `main`'s names. The rules below make that call the helper's
only use in the source, and keep out of a helper what PyHard can't inline, so that a script gets the
rejection at its source line. They don't guarantee that this call is still in the IR. The stage
checks its own conditions on the IR and refuses a script that breaks one. For example, it refuses a
script whose only call of a helper is in code that the translator drops as unreachable, and a script
whose `main` holds a lambda or a nested def, which the stage takes for a helper too. -/

/-- The helpers of `stmts`: the defs other than `main`'s, each with its name and its number of
plain positional parameters, and the def's range. -/
def helpers (stmts : Array (stmt SourceRange)) : Array (String × Nat × SourceRange) :=
  (defs stmts).filterMap fun
    | .FunctionDef a n (.mk_arguments _ _ plain ..) .. =>
      if n.val == entryName then none else some (n.val, plain.val.size, a)
    | _ => none

/-- The helpers' names, each with its number of parameters. -/
def helperArity (stmts : Array (stmt SourceRange)) : Std.HashMap String Nat :=
  Std.HashMap.ofList ((helpers stmts).toList.map fun (x, k, _) => (x, k))

/-- What is wrong with node `n` inside a helper's def, if anything, with a suggested change to the
script. The inlining stage moves only the helper's own body into `main`:
- it refuses a helper that holds a def, a lambda or a class, which each run as a function of their
  own;
- it refuses a helper with a `for` or `while` loop, because the IR records a function's loops on
  the function, and the stage doesn't move those records into `main`.
A generator expression would run as a function of its own too, but the translator lowers one only
inside a loop invariant, and a helper has no loop. The admission pass rejects every type alias.
List, set and dict comprehensions run in the helper's own scope, and the IR keeps no loop record
for them, so they stay admitted. No later stage needs the rejection of an annotated assignment:
neither CPython nor the translator evaluates an annotation inside a function. The rule keeps every
annotation out of a helper, as it does for the helper's parameters and result, so it also rejects
some scripts that would run correctly. -/
def helperForbidden? : Node → Option String
  | .stmt (.FunctionDef ..) | .stmt (.AsyncFunctionDef ..) | .expr (.Lambda ..) =>
    some "a def or lambda inside a helper: it runs as a function of its own, which the inlining stage refuses; write its code in the helper's body"
  | .stmt (.ClassDef ..) =>
    some "a class inside a helper: its body runs as a function of its own, which the inlining stage refuses; use dicts or plain values instead"
  | .stmt (.For ..) | .stmt (.AsyncFor ..) | .stmt (.While ..) =>
    some "a for or while loop inside a helper: the inlining stage refuses a helper with a loop; put the loop in main, or use a comprehension"
  | .expr (.GeneratorExp ..) =>
    some "a generator expression inside a helper: the translator lowers generator expressions only in loop invariants; use a list comprehension"
  | .stmt (.TypeAlias ..) =>
    some "a type alias inside a helper: the admission pass rejects type statements; drop the alias"
  | .stmt (.AnnAssign ..) =>
    some "an annotated assignment inside a helper: the rules keep annotations out of a helper; drop the annotation"
  | _ => none

/-- The nodes inside the def `d` of a helper: those of its walk after the def itself. -/
def helperNodes (d : stmt SourceRange) : Array Node :=
  (AstWalk.nodes #[d]).extract 1

/-- The rejections of what a helper's def holds and mustn't: `helperForbidden?`. -/
def helperBodyRejections (stmts : Array (stmt SourceRange)) : Array Rejection :=
  (defs stmts).flatMap fun d =>
    if !isFunctionDef d || isMainDef d then #[]
    else (helperNodes d).filterMap fun n =>
      (helperForbidden? n).map fun message => { rule := .scriptShape, range := nodeRange n, message }

/-- The identifiers of the top-level statements of `stmts` other than the defs of `main`: a
function def's without its name (its first identifier), any other statement's all. -/
def outsideMainIdentifiers (stmts : Array (stmt SourceRange)) : Array (String × SourceRange) :=
  stmts.flatMap fun s =>
    if isMainDef s then #[]
    else if isFunctionDef s then identifiersButName s
    else identifiers #[s]

/-- The rejections of the names of helpers (`hs`) outside `main`, other than at their defs' names:
a helper calls no helper, itself included, and no import or final call names one. -/
def outsideMainRejections (stmts : Array (stmt SourceRange)) (hs : Std.HashMap String Nat) :
    Array Rejection :=
  (outsideMainIdentifiers stmts).filterMap fun (x, r) =>
    if hs.contains x then
      some { rule := .scriptShape, range := r,
             message := s!"{x} used outside main other than by its def: main is the only function that calls a helper" }
    else none

/-- Whether node `n` starts a part of `main`'s def where no call of a helper is admitted: a def, a
class, a lambda, a generator expression or a type alias, which run in a scope of their own, and an
annotated assignment, whose annotation CPython doesn't evaluate in a function. List, set and dict
comprehensions belong to `main`'s scope (CPython 3.12 runs them in the scope around them). -/
def hidesCalls : Node → Bool
  | .stmt (.FunctionDef ..) | .stmt (.AsyncFunctionDef ..) | .stmt (.ClassDef ..)
  | .stmt (.TypeAlias ..) | .stmt (.AnnAssign ..) | .expr (.Lambda ..) | .expr (.GeneratorExp ..) =>
    true
  | _ => false

/-- The number of nodes of the walk of node `n`: `n` and the nodes inside it. -/
def walkSize : Node → Nat
  | .stmt s => (AstWalk.walkStmt #[] s).size
  | .expr e => (AstWalk.walkExpr #[] e).size

/-- For each node of the walk `ns` of `main`'s def, whether it lies in a part that `hidesCalls`
starts. The walk lists each node right before the nodes inside it, so a part that starts at index
`j` covers the indices from `j` to `j + walkSize` (excluded). The size is computed only for a part
that isn't inside another one, so the sweep is linear. -/
def nestedMarks (ns : Array Node) : Array Bool :=
  (ns.zipIdx.foldl (fun (marks, stop) (n, j) =>
    if j < stop then (marks.push true, stop)
    else if 0 < j && hidesCalls n then (marks.push true, j + walkSize n)
    else (marks.push false, stop)) (#[], 0)).1

/-- Whether node `m` is a call of the helper `x` with as many positional arguments as `hs` gives
it parameters, none starred, and no keywords. -/
def isHelperCall (hs : Std.HashMap String Nat) (x : String) : Option Node → Bool
  | some (.expr (.Call _ (.Name _ f _) args kws)) =>
    f.val == x && hs.get? x == some args.val.size && !args.val.any (· matches .Starred ..) &&
      kws.val.isEmpty
  | _ => false

/-- The identifiers that node `n` holds, split at the dots, as `identifiers` splits them. -/
def splitIdentifiers (n : Node) : Array (String × SourceRange) :=
  (nodeIdentifiers n).flatMap fun (x, a) => (x.splitOn ".").toArray.map (·, a)

/-- Whether node `n` is a `Name`. -/
def isNameNode : Node → Bool
  | .expr (.Name ..) => true
  | _ => false

/-- Whether the identifier `x` of node `n`, at index `j` of the walk `ns` of `main`'s def, is a call
of the helper `x` that the rules admit: `n` is a `Name` right after a call of it that `isHelperCall`
admits (the walk lists a call right before its callee), in no part that `hidesCalls` starts
(`marks`, from `nestedMarks ns`). -/
def helperUseOk (hs : Std.HashMap String Nat) (ns : Array Node) (marks : Array Bool) (x : String)
    (n : Node) (j : Nat) : Bool :=
  isNameNode n && !(marks[j]?.getD true) && 0 < j && isHelperCall hs x ns[j - 1]?

/-- The identifiers of the nodes of the walk `ns` of `main`'s def that name helpers (`hs`), at
every identifier position, each with whether `helperUseOk` admits it. -/
def mainHelperUses (hs : Std.HashMap String Nat) (ns : Array Node) :
    Array (String × SourceRange × Bool) :=
  let marks := nestedMarks ns
  ns.zipIdx.flatMap fun (n, j) =>
    (splitIdentifiers n).filterMap fun (x, r) =>
      if hs.contains x then some (x, r, helperUseOk hs ns marks x n j) else none

/-- The uses of helpers (`hs`) in the defs of `main` among the defs of `stmts`. -/
def mainUses (stmts : Array (stmt SourceRange)) (hs : Std.HashMap String Nat) :
    Array (String × SourceRange × Bool) :=
  (defs stmts).flatMap fun d => if isMainDef d then mainHelperUses hs (AstWalk.nodes #[d]) else #[]

/-- The calls of helpers that `main` makes and the rules admit, each with its helper's name. -/
def mainCalls (stmts : Array (stmt SourceRange)) (hs : Std.HashMap String Nat) :
    Array (String × SourceRange) :=
  (mainUses stmts hs).filterMap fun (x, r, ok) => if ok then some (x, r) else none

/-- The rejections of the uses of helpers (`hs`) in `main` other than calls that the rules admit,
of a second call of a helper, and of a helper that `main` never calls: each helper has exactly one
call, in `main`. -/
def mainCallRejections (stmts : Array (stmt SourceRange)) (hs : Std.HashMap String Nat) :
    Array Rejection :=
  let rej (r : SourceRange) (message : String) : Rejection := { rule := .scriptShape, range := r, message }
  let bad := (mainUses stmts hs).filterMap fun (x, r, ok) =>
    if ok then none
    else some (rej r s!"{x} used in main other than as the callee of a call with its positional arguments, outside any def, lambda, generator expression, class, type alias or annotated assignment inside main")
  let calls := mainCalls stmts hs
  let twice := (repeats calls.toList {}).toArray.map fun (x, r) =>
    rej r s!"a second call of {x}: each helper has one call, in main"
  let called : Std.HashSet String := Std.HashSet.ofList (calls.toList.map (·.1))
  let never := (helpers stmts).filterMap fun (x, _, r) =>
    if called.contains x then none
    else some (rej r s!"{x} is never called by main with its positional arguments")
  bad ++ twice ++ never

/-! ## `literal-attribute-name` -/

/-- The builtins that read or write an attribute by a name given as an argument, other than
`delattr`. -/
def attrBuiltins : List String := ["getattr", "hasattr", "setattr"]

/-- Whether a call of the builtin `f` with `args` and keywords `kws` names its attribute by a str
constant: positional arguments only, none starred, no keywords, the name second, and 2 or 3
arguments for `getattr`, 2 for `hasattr` and 3 for `setattr`. -/
def literalAttrCall (f : String) (args : Array (expr SourceRange))
    (kws : Array (StrataPython.keyword SourceRange)) : Bool :=
  let arity := match f with
    | "getattr" => args.size == 2 || args.size == 3
    | "hasattr" => args.size == 2
    | _ => args.size == 3
  arity && kws.isEmpty && !args.any (· matches .Starred ..) && ((args[1]?).bind strLit?).isSome

/-- What is wrong with node `n` at index `i` of the walk `ns`, if anything: a `delattr`, or a
`getattr`, `hasattr` or `setattr` that isn't the callee of a call that `literalAttrCall` admits.
`AstWalk.nodes` lists a call right before its callee, so a callee is the node right after its
call. -/
def attrProblem (ns : Array Node) (i : Nat) : Node → Option String
  | .expr (.Name _ x _) =>
    if x.val = "delattr" then some "delattr: a script deletes no attribute"
    else if x.val ∈ attrBuiltins then
      match ns[i - 1]? with
      | some (.expr (.Call _ (.Name _ y _) args kws)) =>
        if 0 < i ∧ y.val = x.val ∧ literalAttrCall x.val args.val kws.val = true then none
        else some s!"{x.val} with an attribute name that isn't a str constant"
      | _ => some s!"{x.val} other than as a callee"
    else none
  | _ => none

/-- The rejections of the nodes of the walk `ns` that `attrProblem` finds wrong. -/
def attrNameRejections (ns : Array Node) : Array Rejection :=
  ns.zipIdx.filterMap fun (n, i) => (attrProblem ns i n).map fun message =>
    { rule := .literalAttributeName, message, range := nodeRange n }

/-! ## `output-channel` -/

/-- The builtins that write output, or exit with a message: `print`, `input` (its prompt), `open`,
`breakpoint` and `SystemExit`; also those that the `site` module adds (`help`, `exit`, `quit`,
`copyright`, `credits`, `license`). -/
def outputNames : List String :=
  ["print", "input", "open", "breakpoint", "SystemExit", "help", "exit", "quit", "copyright",
   "credits", "license"]

/-- The rejections of the names among `ns` that are `outputNames`, in any context. -/
def outputRejections (ns : Array Node) : Array Rejection :=
  ns.filterMap fun
    | .expr (.Name r x _) =>
      if x.val ∈ outputNames then
        some { rule := .outputChannel, range := r,
               message := s!"{x.val}: a script writes output only through its task's report functions" }
      else none
    | _ => none

/-! ## The check -/

/-- The rejections of a script's rewritten module body `stmts` by the rules for scripts that call
AWS through `call_boto3`, in source order. -/
def check (stmts : Array (stmt SourceRange)) : Array Rejection :=
  -- AstWalk's walk, not `Admission.nodes`, which adds a node for the access that a getattr call makes.
  let ns := AstWalk.nodes stmts
  let hs := helperArity stmts
  let all := runtimeNameRejections (identifiers stmts) ++ sdkImportRejections ns ++
    shapeRejections stmts ++ defNameRejections stmts ++ mainUseRejections stmts ++
    suspendRejections ns ++ helperBodyRejections stmts ++ outsideMainRejections stmts hs ++
    mainCallRejections stmts hs ++ attrNameRejections ns ++ outputRejections ns
  (all.toList.mergeSort fun a b => a.range.start.byteIdx ≤ b.range.start.byteIdx).toArray

end

end StrataPython.Admission.AwsScript
