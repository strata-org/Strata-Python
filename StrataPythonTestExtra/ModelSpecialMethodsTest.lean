/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module
meta import StrataPython.Admission.ModelTableProps
meta import StrataPythonTest.Util.Python

/-! # The special methods of each operation, checked against CPython 3.12

For each `Operation` of `StrataPython/Admission/ModelTable.lean`, CPython 3.12 runs a small
program that applies the operation to an instance `x` of a class whose special methods record
their calls. For an operation whose first method CPython uses, the class defines every method of
the table, and then the methods from the `i`-th on, for each `i`; the first call must be the
first method, and then the `i`-th. For an operation
whose methods CPython uses all, the class defines them all, and each must be called. `callable`
and the abstract classes' `isinstance` tests call nothing: each must be true for a class that
defines every method, and false for one that lacks a method that `object` doesn't give.
`Operation.mem_all` shows that `Operation.all` lists every operation. The test needs Python 3.12,
as `findPython3` finds it; `SKIP_PYTHON_TESTS=1` skips it.
-/

namespace StrataPython.ModelSpecialMethodsTest

open StrataPython.Admission.Model

/-- A program that applies `op` to `x`; `y` is a second instance of the same class. -/
private meta def program : Operation → String
  | .truth => "bool(x)"
  | .len => "len(x)"
  | .iter => "for _ in x: pass"
  | .next => "next(x)"
  | .asyncIter => "async def f():\n    async for _ in x: pass\nasyncio.run(f())"
  | .contains => "1 in x"
  | .getItem => "x[0]"
  | .setItem => "x[0] = 1"
  | .delItem => "del x[0]"
  | .call => "x()"
  | .with => "with x: pass"
  | .asyncWith => "async def f():\n    async with x: pass\nasyncio.run(f())"
  | .await => "async def f():\n    await x\nasyncio.run(f())"
  | .hash => "hash(x)"
  | .hashKey => "{x: 1}[y]"
  | .eqElement => "x in [y]"
  | .ltElement => "sorted([x, 1])\nsorted([1, x])"
  | .gtElement => "max(x, 1)\nmax(1, x)"
  | .sumElement => "sum([x, y])"
  | .toList => "list(x)"
  | .formatPercent => "'%s' % x"
  | .decode => "str(x, 'utf-8')"
  | .str => "str(x)"
  | .repr => "repr(x)"
  | .format => "format(x, '')"
  | .int => "int(x)"
  | .float => "float(x)"
  | .complex => "complex(x)"
  | .index => "operator.index(x)"
  | .bytes => "bytes(x)"
  | .abs => "abs(x)"
  | .round => "round(x)"
  | .floor => "math.floor(x)"
  | .ceil => "math.ceil(x)"
  | .trunc => "math.trunc(x)"
  | .neg => "-x"
  | .pos => "+x"
  | .invert => "~x"
  | .reversed => "reversed(x)"
  | .binary .divmod .left => "divmod(x, 1)"
  | .binary .divmod .right => "divmod(1, x)"
  | .binary o .left => s!"x {o.symbol} 1"
  | .binary o .right => s!"1 {o.symbol} x"
  | .inplace o => s!"z = x\nz {o.symbol}= 1"
  | .compare o .left => s!"x {o.symbol} 1"
  | .compare o .right => s!"1 {o.symbol} x"
  | .setAttr => "x.f = 1"
  | .delAttr => "del x.f"
  | .classAttribute => "class P:\n    a = x\np = P()\np.a\np.a = 1\ndel p.a"
  | .callable => "LOG.append(str(callable(x)))"
  | .isAbc a => s!"LOG.append(str(isinstance(x, collections.abc.{a.name})))"

/-- The harness: `run(code, names)` makes a class with the special methods `names`, each of
which records its call, runs `code`, and prints the calls, then `!` and the name of an
exception that `code` raises. -/
private meta def harness : String := "import asyncio, collections.abc, math, operator, warnings
warnings.simplefilter('ignore')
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
    if name in ('__enter__', '__aiter__', '__radd__'): return self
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
            LOG.append(name)
            return self if name == '__aenter__' else False
    elif name == '__anext__':
        async def m(self, *args):
            LOG.append(name)
            raise StopAsyncIteration
    else:
        def m(self, *args):
            LOG.append(name)
            return _ret(name, self, args)
    return m
def run(code, names):
    cls = type('L', (), {n: _method(n) for n in names})
    x, y = cls(), cls()
    LOG.clear()
    try:
        exec(code, {'x': x, 'y': y, 'asyncio': asyncio, 'math': math, 'operator': operator,
                    'collections': collections, 'LOG': LOG})
    except Exception as e:
        LOG.append('!' + type(e).__name__)
    print(' '.join(LOG))
"

/-- A case: an operation, the methods that its class defines, and what to check. -/
private structure Case where
  op : Operation
  defined : Array String
  /-- The method that must be called first, or `none` when every defined method must be
      called. -/
  first : Option String

/-- Every special method of the table. -/
private meta def allMethods : Array String :=
  Operation.all.foldl (init := #[]) fun acc op =>
    op.methods.1.foldl (init := acc) fun acc m => if acc.contains m then acc else acc.push m

/-- The cases of every operation. A class that defines every method of the table shows that
CPython looks up no other method of the table first. -/
private meta def cases : Array Case := Id.run do
  let mut out := #[]
  for op in Operation.all do
    let (ms, all) := op.methods
    if ms.isEmpty then continue
    -- `callable` and the abstract classes' tests call nothing: they are true when the class
    -- defines every method, and false when it lacks one that `object` doesn't give.
    if op matches .callable | .isAbc _ then
      out := out.push { op, defined := ms, first := some "True" }
      for m in ms do
        unless m == "__hash__" do
          out := out.push { op, defined := ms.erase m, first := some "False" }
      continue
    if all then out := out.push { op, defined := ms, first := none }
    else
      out := out.push { op, defined := allMethods, first := ms[0]? }
      for i in [0:ms.size] do
        out := out.push { op, defined := ms.extract i, first := ms[i]? }
  return out

/-- A Python string literal of `s`. -/
private meta def pyStr (s : String) : String :=
  "'" ++ (s.replace "\\" "\\\\" |>.replace "'" "\\'" |>.replace "\n" "\\n") ++ "'"

/-- The failure of a case, given the calls that CPython printed for it. -/
private meta def check (c : Case) (line : String) : Option String :=
  let calls := (line.splitOn " ").filter (!·.isEmpty)
  let ok := match c.first with
    | some m => calls.head? == some m
    | none => c.defined.all calls.contains
  if ok then none
  else some s!"{c.op.text} with {c.defined}: expected {c.first.getD "every method"}, CPython called {calls}"

private meta def runAll : IO Unit := do
  if let some skip ← IO.getEnv "SKIP_PYTHON_TESTS" then
    if !skip.isEmpty then return
  let python ← findPython3 (minVersion := 12) (maxVersion := 12)
  let script := harness ++ "\n".intercalate (cases.toList.map fun c =>
    s!"run({pyStr (program c.op)}, [{", ".intercalate (c.defined.toList.map pyStr)}])") ++ "\n"
  let out ← IO.Process.output { cmd := python.toString, args := #["-I", "-c", script] }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"the harness failed: {out.stderr}"
  let lines := (out.stdout.splitOn "\n").toArray
  let fails := (cases.zipWith (fun c l => check c l) lines).filterMap id
  unless lines.size == cases.size + 1 && fails.isEmpty do
    throw <| IO.userError ("\n".intercalate fails.toList ++ s!"\n{lines.size - 1} lines for {cases.size} cases")

#guard_msgs in
#eval runAll

end StrataPython.ModelSpecialMethodsTest
