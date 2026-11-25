/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPython
meta import StrataPython.Admission
meta import StrataPython.ReadPython
meta import StrataDDM.Util.IO
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Dyn.TestUtil

/-! # The operations of each syntax form, checked against CPython 3.12

`nodeOperations` (`StrataPython/Admission/Models.lean`) says which operations a node applies to
its operands, and `model-special-methods` admits an operation on an instance of a model class
only if the model defines the operation's special methods. So every special method that CPython
calls on an operand must be among the methods of the operations that `nodeOperations` gives it.

For each form that `nodeOperations` handles, this test parses a small program that applies the
form to a name `x`, collects the operations that `nodeOperations` gives `x`, checks that the forms
give exactly the operations that `Operation.checkedByPass` names, and runs the program
in CPython 3.12 with `x` an instance of a class that defines every special method of the table
and records the calls on `x`. The methods that CPython calls must be exactly the methods that
admission requires: the first method of each operation whose first method CPython uses, and
every method of each operation whose methods CPython uses all. An operation without methods
needs no check, since `model-special-methods` admits it on no instance. The test
needs Python 3.12, as `findPython3` finds it; `SKIP_PYTHON_TESTS=1` skips it.
-/

namespace StrataPython.ModelNodeOperationsTest

open StrataPython (withPython)
open StrataPython.Admission
open StrataPython.Admission.Model
open StrataPython.Dyn.TestUtil (compilePython)

/-- The programs, one per syntax form. Each uses `x`; `y` is a second instance of the same class,
`d` the dict `{0: 2}`, and `f` a function that takes any arguments. `x`'s hash is 0, so `x` meets
the key 0 in a set or a dict, which makes CPython call `x.__eq__` too. A class body's value is
then read, written and deleted through an instance, which uses its descriptor methods. -/
private meta def forms : Array String := #[
  "x()", "f(*x)", "len(x)", "bool(x)", "str(x)", "repr(x)", "ascii(x)", "format(x)", "int(x)",
  "float(x)", "complex(x)", "hash(x)", "abs(x)", "round(x)", "reversed(x)", "bytes(x)",
  "list(x)", "tuple(x)", "sorted(x)", "callable(x)", "print(x)", "divmod(x, 1)", "divmod(1, x)",
  "set(x)", "frozenset(x)", "sum(x)", "enumerate(x)", "zip(x)", "iter(x)", "next(x)",
  "next(iter(x, 0))", "str(x, 'utf-8')", "str(x, encoding='utf-8')", "bytes(x, 'utf-8')",
  "int(x, 10)",
  "x + 1", "1 + x", "x - 1", "1 - x", "x * 1", "1 * x", "x @ 1", "1 @ x", "x / 1", "1 / x",
  "x // 1", "1 // x", "x % 1", "1 % x", "'%s' % x", "x ** 1", "1 ** x", "x << 1", "1 << x",
  "x >> 1", "1 >> x", "x & 1", "1 & x", "x | 1", "1 | x", "x ^ 1", "1 ^ x",
  "x == 1", "1 == x", "x != 1", "1 != x", "x < 1", "1 < x", "x <= 1", "1 <= x", "x > 1",
  "1 > x", "x >= 1", "1 >= x", "x in [1]", "x in (1,)", "x in {0, 1}", "x in d", "x not in d",
  "1 in x", "1 not in x", "x is None",
  "not x", "-x", "+x", "~x", "x and 1", "x or 1", "1 if x else 2",
  "x[0]", "x[0] = 1", "del x[0]", "x[0] += 1", "x.f = 1", "del x.f",
  "f'{x}'", "f'{x!s}'", "f'{x!r}'", "f'{x!a}'",
  "async def g():\n    await x\nasyncio.run(g())",
  "{0: 1, x: 2}", "{0, x}", "{*x}", "[*x]", "(*x,)",
  "[a for a in x]", "{a for a in x}", "{a: 1 for a in x}", "list(a for a in x)",
  "[a for a in [1] if x]",
  "async def g():\n    return [a async for a in x]\nasyncio.run(g())",
  "if x:\n    pass", "while x:\n    break", "assert x",
  "for _ in x:\n    pass",
  "async def g():\n    async for _ in x:\n        pass\nasyncio.run(g())",
  "with x:\n    pass",
  "async def g():\n    async with x:\n        pass\nasyncio.run(g())",
  "a, b = x", "[a, b] = x", "z = 1\nz += x", "z = '%s'\nz %= x",
  "class P:\n    a = x\np = P()\np.a\np.a = 1\ndel p.a",
  "class P:\n    a: int = x\np = P()\np.a\np.a = 1\ndel p.a"]

/-- Forms whose operations hold for every type that the target may have: CPython uses only some
of them for one target. The methods that CPython calls must be among those that admission
requires, and must include one of them. -/
private meta def unionForms : Array String := #[
  "y = {}\ny |= x", "y = set()\ny |= x", "y = 0\ny |= x",
  "y = d.keys()\nz = y | x", "y = d.keys()\nz = y & x", "y = d.keys()\nz = y - x",
  "y = d.keys()\nz = y ^ x", "y = 0\nz = y | x", "y = 0\nz = y - x",
  "y = d.keys()\ny -= x", "y = d.keys()\ny &= x", "y = d.keys()\ny ^= x", "y = 0\ny -= x",
  "y = []\ny += x", "y = ()\ny += x", "y = ''\ny += x", "y = []\ny *= x"]

/-- The harness: `run(code)` runs `code` with `x` and `y` instances of a class that defines the
special methods `NAMES`, each of which records its calls on `x`, and prints the calls. -/
private meta def harness (names : Array String) : String :=
  let list := ", ".intercalate (names.toList.map fun n => s!"'{n}'")
  s!"import asyncio, contextlib, io, warnings
warnings.simplefilter('ignore')
NAMES = [{list}]
LOG = []
def _ret(name, self, args):
    if name in ('__bool__', '__ne__', '__lt__', '__le__', '__gt__', '__ge__', '__contains__',
                '__exit__'):
        return False
    if name == '__eq__': return True
    if name in ('__iter__', '__reversed__', '__await__'): return iter(())
    if name == '__getitem__':
        if args[0] == 0: return 0
        raise IndexError
    if name in ('__enter__', '__aiter__'): return self
    if name in ('__str__', '__repr__', '__format__'): return ''
    if name == '__float__': return 0.0
    if name == '__complex__': return 0j
    if name == '__bytes__': return b''
    if name == '__setattr__': return object.__setattr__(self, *args)
    if name in ('__setitem__', '__delitem__', '__delattr__', '__set_name__', '__set__',
                '__delete__'):
        return None
    return 0
def _method(name):
    if name in ('__aenter__', '__aexit__'):
        async def m(self, *args):
            if self is X[0]: LOG.append(name)
            return self if name == '__aenter__' else False
    elif name == '__anext__':
        async def m(self, *args):
            if self is X[0]: LOG.append(name)
            raise StopAsyncIteration
    else:
        def m(self, *args):
            if self is X[0]: LOG.append(name)
            return _ret(name, self, args)
    return m
X = [None]
def run(code):
    cls = type('L', (), \{n: _method(n) for n in NAMES})
    x, y = cls(), cls()
    X[0] = x
    LOG.clear()
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            exec(code, \{'x': x, 'y': y, 'd': \{0: 2}, 'f': lambda *a, **k: None,
                        'asyncio': asyncio})
    except Exception:
        pass
    print(' '.join(LOG))
"

/-- Every special method of the table. -/
private meta def allMethods : Array String :=
  Operation.all.foldl (init := #[]) fun acc op =>
    op.methods.1.foldl (init := acc) fun acc m => if acc.contains m then acc else acc.push m

/-- A Python string literal of `s`. -/
private meta def pyStr (s : String) : String :=
  "'" ++ (s.replace "\\" "\\\\" |>.replace "'" "\\'" |>.replace "\n" "\\n") ++ "'"

/-- The operations that `nodeOperations` gives `x` in `stmts`. -/
private meta def operationsOfX (stmts : Array (StrataPython.stmt StrataDDM.SourceRange)) :
    Array Operation :=
  let builtinOf : StrataPython.expr StrataDDM.SourceRange → Option String
    | .Name _ n _ => if allBuiltinsSet.contains n.val then some n.val else none
    | _ => none
  (StrataPython.AstWalk.nodes stmts).foldl (init := #[]) fun acc n =>
    (nodeOperations builtinOf n).foldl (init := acc) fun acc (e, op) => match e with
      | .Name _ v _ => if v.val == "x" then acc.push op else acc
      | _ => acc

private meta def runAll : IO Unit := withPython fun pythonCmd => IO.FS.withTempDir fun tmp => do
  if let some skip ← IO.getEnv "SKIP_PYTHON_TESTS" then
    if !skip.isEmpty then return
  let python ← findPython3 (minVersion := 12) (maxVersion := 12)
  let all := forms ++ unionForms
  let mut expected : Array (Array Operation) := #[]
  for (src, i) in all.zipIdx do
    let file := tmp / s!"form{i}.py"
    IO.FS.writeFile file (src ++ "\n")
    let ion ← compilePython pythonCmd file tmp
    let bytes ← StrataDDM.Util.readBinInputSource ion.toString
    let stmts ← match StrataPython.readPythonStrataBytes ion.toString bytes with
      | .ok s => pure s
      | .error e => throw <| IO.userError s!"{src}: {e}"
    expected := expected.push (operationsOfX stmts)
  -- The forms give every operation that the pass checks, and only those.
  let given := expected.foldl (init := #[]) fun acc ops =>
    ops.foldl (fun acc op => if acc.contains op then acc else acc.push op) acc
  let missing := Operation.all.filter fun op => op.checkedByPass && !given.contains op
  let extra := given.filter (!·.checkedByPass)
  unless missing.isEmpty && extra.isEmpty do
    throw <| IO.userError s!"the forms give no {reprStr missing}, and they give {reprStr extra}, which checkedByPass excludes"
  let script := harness allMethods ++ "\n".intercalate (all.toList.map fun c => s!"run({pyStr c})") ++ "\n"
  let out ← IO.Process.output { cmd := python.toString, args := #["-I", "-c", script] }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"the harness failed: {out.stderr}"
  let lines := (out.stdout.splitOn "\n").toArray
  unless lines.size == all.size + 1 do
    throw <| IO.userError s!"{lines.size - 1} lines for {all.size} forms"
  let fails := (all.zip (expected.zip lines)).filterMap fun (src, ops, line) =>
    let calls := (line.splitOn " ").filter (!·.isEmpty)
    -- The methods that admission requires: an operation's first method, or all its methods.
    -- `callable` and the abstract classes' `isinstance` call nothing.
    let calling := ops.filter fun op => !(op matches .callable | .isAbc _)
    let required := calling.foldl (init := #[]) fun acc op =>
      let (ms, all) := op.methods
      (if all then ms else ms.extract 0 1).foldl (init := acc) fun acc m =>
        if acc.contains m then acc else acc.push m
    let called := calls.foldl (fun acc m => if acc.contains m then acc else acc.push m) #[]
    if ops.any (·.methods.1.isEmpty) then none
    else if unionForms.contains src then
      if called.all required.contains && called.any required.contains then none
      else some s!"{src}: CPython called {called}, but nodeOperations requires {required}"
    else if required.all called.contains && called.all required.contains then none
    else some s!"{src}: CPython called {called}, but nodeOperations requires {required}"
  unless fails.isEmpty do
    throw <| IO.userError ("\n".intercalate fails.toList)

#guard_msgs in
#eval runAll

end StrataPython.ModelNodeOperationsTest
