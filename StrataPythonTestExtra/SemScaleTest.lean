/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import StrataPythonTest.Util.SemDiff
meta import StrataPythonTest.Util.Python
meta import StrataPythonTest.Util.TraceSource

/-! # Loops of calls and container writes run fast, and large values fit the native stack
Runs `pydyn run` on loops of 200000 steps: calls that each allocate a kwargs dict and a list, calls
that take both kinds of defaults from the function object, and writes that grow a dict, a list and a
set, deletions that shrink a list, the iteration of a non-ASCII `str`, a loop after many iterators
of a non-ASCII `str` that stopped early, the walks of a tuple of a million members, an empty `str`
repeated `2 ** 40` times, indexing and growing a non-ASCII `str`, the hash of a tuple of a million
members, and the reprs of a tuple, a list and a dict of 100,000 members, `<` of two tuples nested
800 deep, `==` of two tuples that share their parts 16 levels deep, and a class whose metaclass's
`mro()` returns `super().mro()` after three `issubclass` checks on the class, at the end of a chain
of 1,500 classes, all with pydyn's default
stack, at costs that docs/PythonToDyn.md §13.6 states.  Each run takes a few seconds of CPU time,
and the test fails if one takes more than 30 seconds of it; a store or a container that copied
itself on each write would take about a minute.  It measures the CPU time of `pydyn`, not the time
on the clock, so that a busy build host doesn't make it fail.  Each run is killed if it doesn't end
within 600 seconds on the clock, so that a run that hangs fails the test instead of stalling the
build.

The runs of `programs` and the four runs of `<` run in parallel, then those of `stackPrograms`,
`kwargsPrograms` and `classPrograms`, list by list. Each list runs as many runs at once as fit in
2 GB, if every run takes as much memory as the list's largest run took when measured (the counts at
the calls of `runParallel`). The test waits for every run of a list, then reports the first failure
in the list's order. With `SEM_SCALE_TIME=1`, and for `slowPrograms`, the runs run one at a time.
Each run's CPU time counts only its own processes, so the 30-second limits keep their meaning.

With `SEM_SCALE_TIME=1` it also checks how one cost grows: `<` of two tuples that differ only
innermost, nested 1,000 deep, may take at most 4.5 times its time at 500 deep, as a cost in the
square of the depth does (CPython's), where one in its cube took 6.5 to 8.5 times in our runs.
Without it, the test still runs both comparisons and checks their answers, but does not compare
their times: under load that comes and goes, the ratio of even their CPU times has reached 5, so
the comparison is not reliable enough for a build.

Some library rules loop over one long value inside one step: `stackPrograms` runs a sort of
200,000 pairs, a `max` and a `list.index` over 300,000 pairs and the `list` of the items of a dict
of 400,000 entries with 8 MB, and a sort of 20,000 pairs with 1 MB.  It also runs 16 library
operations that read all the entries of a dict of 100,000 keys, such as the `repr` of `d.keys()`,
`dict(d)` and `set(d)`, with 8 MB.

`stackPrograms` also runs, with 8 MB, `==` of two tuples that share their parts 19 levels deep,
about a million member comparisons in one operation, and a `typing.Union` of 500 classes, whose
deduplication compares every pair of its classes.

The list `stackPrograms` also runs one operation over one value of a million members (`repr`,
`str.join`, `list(range(…))`, a starred set display, sets, dict writes and lookups, membership and
`==` of tuples of numbers, `str`s or objects, a frozenset of two tuples that hold objects), with a
native stack of 8 MB (`LEAN_STACK_SIZE_KB`; pydyn's own default is 1 GiB), and some of them with
1 MB, which shows that the stack doesn't grow with the value's size.  It also runs the reprs of a
list, a tuple and a dict of exactly 2^24 characters, the output's length limit, which print, and
one character past it, which stop with the length gap, and those of a list and a dict that grow
during their own repr, which stop with it too, and the hash of a union of 1,600 classes, which
walks all its arguments and then stops with a gap, since a class's hash depends on its address.
With `SEM_SCALE_TIME=1`, the test also checks that `<` on tuples nested 2,000 deep whose members
differ in size takes less than 6 times as long as at 1,000 deep, as a quadratic cost does.

The list `kwargsPrograms` runs, with 8 MB, calls with a keyword dict of 100,000 `str` keys: to a
Python function, to `dict`, `dict.update`, `int`, `sorted`, `enumerate`, `NameError`,
`dataclasses.field`, a dataclass's `__init__`, `dataclasses.replace`, a class statement's
`__init_subclass__` and `TypedDict`.  It also runs two programs whose keyword dicts have two keys:
the order of a call's keyword errors, and a key that is a seeded hash, which stops with a gap.
Each of these runs fails if it takes more than 30 seconds of CPU time, as the loops of 200,000
steps do.

The list `classPrograms` runs class statements with 8 MB: a class with 100,000 `__slots__`, an
instance of it, and a write and a read of its last slot; the errors of an item of `__slots__` after
50,000 names (an `int`, a name that is not an identifier, a second `__dict__`, and a class variable
that the last name names); a chain of 300 classes with an instance and an attribute; a class
with 300 bases; and a class with two bases, the first at the end of a chain of 300 classes.

When `SEM_SCALE` is set, it also runs `slowPrograms` with 8 MB, each of which takes from 6 seconds
to two minutes of CPU time: `<` of two tuples nested 8,999 deep, below the model's C depth limit; the
reprs of a tuple that shares its parts (6,291,452 characters) and of a set of 1,000,000 members;
`str.join` of the `str`s of 1,000,000 `int`s; `==` of a dict's keys and a set, `^` of two dicts'
items and the `set` of a dict's keys, for dicts of 400,000 entries; `==` of two unions of 1,600
classes; a dict lookup of a union of 400 `GenericAlias`es; 15 library operations that read all
the entries of a dict of 1,000,000 keys, which take 3 GB of memory; and a chain of 999 classes, the
longest whose instance the model makes, with an instance and an attribute. With `SEM_SCALE`, it also pins a
known limit: an instance of a class whose MRO has 3,500 classes overflows 8 MB of native stack,
while the class statement alone runs within 8 MB, and the instance runs with pydyn's own stack;
each of these three runs takes about 100 seconds of CPU time.
-/

namespace StrataPython.SemScaleTest

/-- The loops, each with the line its run's globals must hold. -/
private meta def programs : List (String × String × String) := [
  ("calls", "def f():\n    return [1]\ni = 0\nwhile i < 200000:\n    x = f()\n    i = i + 1\n",
    "i = 200000"),
  ("calls with defaults", "def f(a, b=[], *, c=2):\n    return b\n\
    i = 0\nwhile i < 200000:\n    x = f(i)\n    i = i + 1\n", "i = 200000"),
  ("dict", "d = {}\ni = 0\nwhile i < 200000:\n    d[i] = i\n    i = i + 1\nn = i\n",
    "n = 200000"),
  ("list", "l = []\ni = 0\nwhile i < 200000:\n    l += [i]\n    i = i + 1\nn = i\n",
    "n = 200000"),
  ("set", "s = {-1}\ni = 0\nwhile i < 200000:\n    s |= {i}\n    i = i + 1\nn = i\n",
    "n = 200000"),
  ("list deletion", "l = [0] * 200000\ni = 200000\nwhile i > 0:\n    del l[-1]\n    i = i - 1\n",
    "l = []"),
  ("non-ASCII str iteration", "s = 'é' * 200000\nn = 0\nfor c in s:\n    n = n + 1\n",
    "n = 200000"),
  ("stopped str iterators", "i = 0\nwhile i < 100000:\n    for c in 'éa':\n        break\n    i = i + 1\n\
    l = [0] * 100000\nn = 0\nfor x in l:\n    n = n + 1\n", "n = 100000"),
  ("long tuples", "t = (0,) * 1000000\na = t == t[:]\nb = 1 in t\nc = t < t[:]\n", "c = False"),
  ("empty str repetition", "s = '' * 2 ** 40\n", "s = ''"),
  ("non-ASCII str indexing", "s = 'é' * 100000\nn = 0\ni = 0\nwhile i < 100000:\n    \
    if s[i] == 'é':\n        n = n + 1\n    i = i + 1\n", "n = 100000"),
  ("str concatenation", "s = ''\ni = 0\nwhile i < 100000:\n    s += 'é'\n    i = i + 1\n\
    n = len(s)\ndel s\n", "n = 100000"),
  ("hash of a long tuple", "t = (0,) * 1000000\nr = len({t})\ndel t\n", "r = 1"),
  ("reprs of long containers", "t = (0,) * 100000\nl = [0] * 100000\nd = {}\ni = 0\n\
    while i < 100000:\n    d[i] = i\n    i = i + 1\na = len(repr(t))\nb = len(repr(l))\n\
    c = len(repr(d))\ndel t, l, d\n", "c = 1377780"),
  ("deep tuple comparison", "a = 0\nb = 0\ni = 0\nwhile i < 800:\n    a = (a,)\n    b = (b, 1)\n    \
    i = i + 1\nr = a < b\ndel a, b\n", "r = True"),
  ("shared tuples", "t = ()\ni = 0\nwhile i < 16:\n    t = (t, t)\n    i = i + 1\n\
    r = (t,) == (t,)\ndel t\n", "r = True"),
  ("long MRO from a metaclass's mro()", "B = object\nfirst = None\ni = 0\nwhile i < 1500:\n    \
    class B(B):\n        pass\n    if first is None:\n        first = B\n    i = i + 1\n\
    class U:\n    pass\nseen = []\nclass M(type):\n    def mro(cls):\n        \
    seen.append((issubclass(cls, first), issubclass(cls, B), issubclass(cls, U)))\n        \
    return super().mro()\nclass D(B, metaclass=M):\n    pass\nn = (len(D.__mro__), seen[0])\n\
    del B, D, M, U, first, seen\n", "n = (1502, (True, True, False))")]

/-- A Python program that runs `pydyn run FILE`, and kills the run if it doesn't end within 600
seconds on the clock. It prints the run's exit code (`timeout` if it was killed) and its CPU time in
ms (user and system) on a first line, then the run's output. -/
private meta def cpuTime : String :=
  "import resource, subprocess, sys\n\
   try:\n    \
     r = subprocess.run(sys.argv[1:], capture_output=True, timeout=600)\n    \
     code, out, err = str(r.returncode), r.stdout, r.stderr\n\
   except subprocess.TimeoutExpired as e:\n    \
     code, out, err = 'timeout', e.stdout or b'', e.stderr or b''\n\
   u = resource.getrusage(resource.RUSAGE_CHILDREN)\n\
   sys.stdout.write(f'{code} {int((u.ru_utime + u.ru_stime) * 1000)}\\n')\n\
   sys.stdout.flush()\n\
   sys.stdout.buffer.write(out)\n\
   sys.stderr.buffer.write(err)\n"

/-- `<` of two tuples nested `d` deep that differ only innermost: CPython compares about `d²/2`
members. -/
private meta def sameShape (d : Nat) : String :=
  s!"a = ()\nb = (1,)\ni = 0\nwhile i < {d}:\n    a = (a,)\n    b = (b,)\n    i = i + 1\n\
    r = a < b\ndel a, b\n"

/-- A program that makes 1,600 classes and the union `u` of `int` and all of them. -/
private meta def wideUnion : String :=
  "cs = []\nfor i in range(1600):\n    class C:\n        pass\n    cs.append(C)\nu = int\n\
    for c in cs:\n    u = u | c\n"

/-- A program that makes the dict `d` of the 100,000 `str` keys `'a0'`, …, `'a99999'`, the
keyword arguments of the calls of `kwargsPrograms`. -/
private meta def manyKeys : String := "d = {f'a{i}': i for i in range(100000)}\n"

/-- `body` run in a `try`, `r` the message of its `TypeError`. -/
private meta def typeErrorOf (body : String) : String :=
  s!"try:\n    {body}\n    r = 'ok'\nexcept TypeError as x:\n    r = str(x)\n"

/-- The calls with a keyword dict of 100,000 `str` keys, then two programs whose keyword dicts
have two keys, each with the line its run's output must hold, as CPython 3.12 gives it, or the
model's gap where it has one; all run with 8 MB.  CPython raises `TypeError`s for
`enumerate([], **d)` ("enumerate() takes at most 2 arguments (100001 given)"),
`class X(TypedDict, **d)` ("_TypedDictMeta.__new__() got an unexpected keyword argument 'a0'") and
`dataclasses.field(default=1, **d)` with `'default'` among the keys ("dataclasses.field() got
multiple values for keyword argument 'default'"). -/
private meta def kwargsPrograms : List (String × String × String) := [
  ("a call of a function with **kw", manyKeys ++ "def f(**kw):\n    return len(kw)\nr = f(**d)\ndel d\n",
    "r = 100000"),
  ("dict(**d)", manyKeys ++ "r = len(dict(**d))\ndel d\n", "r = 100000"),
  ("dict.update(**d)", manyKeys ++ "e = {}\ne.update(**d)\nr = len(e)\ndel d, e\n", "r = 100000"),
  ("int(**d)", manyKeys ++ typeErrorOf "int(**d)" ++ "del d\n",
    "r = 'int() takes at most 2 keyword arguments (100000 given)'"),
  ("sorted([], **d)", manyKeys ++ typeErrorOf "sorted([], **d)" ++ "del d\n",
    "r = 'sort() takes at most 2 keyword arguments (100000 given)'"),
  ("enumerate([], **d)", manyKeys ++ typeErrorOf "enumerate([], **d)" ++ "del d\n",
    "--- gap the message of this wrong call of enumerate depends on how it is called"),
  ("dataclasses.field(**d)", "import dataclasses\n" ++ manyKeys ++ typeErrorOf "dataclasses.field(**d)" ++
    "del d\n", "r = \"field() got an unexpected keyword argument 'a0'\""),
  ("dataclasses.field(default=1, **d) with 'default' last", "import dataclasses\n" ++ manyKeys ++
    "d['default'] = 2\n" ++ typeErrorOf "dataclasses.field(default=1, **d)" ++ "del d\n",
    "--- gap a TypeError that names a function is not modelled yet"),
  ("class X(TypedDict, **d)", "from typing import TypedDict\n" ++ manyKeys ++
    "try:\n    class X(TypedDict, **d):\n        a: int\n    r = 'ok'\nexcept TypeError as x:\n    r = str(x)\n",
    "--- gap _TypedDictMeta.__new__ with keywords other than total is not modelled yet"),
  ("NameError(**d)", manyKeys ++ typeErrorOf "NameError(**d)" ++ "del d\n",
    "r = 'NameError() takes at most 1 keyword argument (100000 given)'"),
  ("a class statement's keywords to __init_subclass__", manyKeys ++
    "class B:\n    def __init_subclass__(cls, **kw):\n        cls.n = len(kw)\nclass C(B, **d):\n    pass\n\
    r = C.n\ndel d\n", "r = 100000"),
  ("a call of def f(a)", manyKeys ++ "def f(a):\n    return a\n" ++ typeErrorOf "f(**d)" ++ "del d\n",
    "r = \"f() got an unexpected keyword argument 'a0'\""),
  ("a call of def f(a, **kw) with 'a' last", manyKeys ++ "d['a'] = 3\ndef f(a, **kw):\n    return a\n" ++
    typeErrorOf "f(1, **d)" ++ "del d\n", "r = \"f() got multiple values for argument 'a'\""),
  ("a dataclass's __init__ with 'x' first", "import dataclasses\n@dataclasses.dataclass\nclass P:\n    x: int\n\
    d = {'x': 2, **{f'a{i}': i for i in range(100000)}}\n" ++ typeErrorOf "P(1, **d)" ++ "del d\n",
    "r = \"P.__init__() got multiple values for argument 'x'\""),
  ("a dataclass's __init__ with 'x' last", "import dataclasses\n@dataclasses.dataclass\nclass P:\n    x: int\n" ++
    manyKeys ++ "d['x'] = 2\n" ++ typeErrorOf "P(1, **d)" ++ "del d\n",
    "r = \"P.__init__() got an unexpected keyword argument 'a0'\""),
  ("dataclasses.replace(p, **d)", "import dataclasses\n@dataclasses.dataclass\nclass P:\n    x: int\n" ++
    manyKeys ++ typeErrorOf "dataclasses.replace(P(1), **d)" ++ "del d\n",
    "r = \"P.__init__() got an unexpected keyword argument 'a0'\""),
  -- The keywords are checked in order: the first unexpected one and the first one that a positional
  -- argument already gave decide which error a call raises.
  ("the order of a call's keyword errors", "def f(a):\n    return a\n" ++
    (typeErrorOf "f(1, **{'b': 2, 'a': 3})").replace "r =" "r1 =" ++
    (typeErrorOf "f(1, **{'a': 3, 'b': 2})").replace "r =" "r2 =" ++ "r = (r1, r2)\n",
    "r = (\"f() got an unexpected keyword argument 'b'\", \"f() got multiple values for argument 'a'\")"),
  -- A key whose number depends on the hash seed stops with a gap, as before.
  ("a keyword that is a seeded hash", "d = {1: 0, hash('a'): 0}\ndef f(**kw):\n    return len(kw)\n" ++
    typeErrorOf "f(**d)", "--- gap a hash whose number the model does not know")]

/-- A class statement whose `__slots__` are the 50,000 names `'a0'`, …, `'a49999'` followed by the
items `extra`, with the class body's other lines `body`, run in a `try`, `r` the message of its
exception of the class `exc`. -/
private meta def slotsErrorOf (extra exc : String) (body : String := "") : String :=
  s!"try:\n    class A:\n        __slots__ = tuple(['a%d' % i for i in range(50000)]{extra})\n{body}    \
    r = 'ok'\nexcept {exc} as x:\n    r = str(x)\n"

/-- A chain of `n` classes, each the only base of the next, an instance `o` of the last one and its
attribute `o.x`; `r` is the length of the last class's MRO and `o.x`. -/
private meta def chainOf (n : Nat) : String :=
  s!"B = object\nfor j in range({n}):\n    class C(B):\n        pass\n    B = C\no = B()\no.x = 1\n\
    r = (len(B.__mro__), o.x)\n"

/-- A class `C` whose bases are `n - 2` new classes, so that its MRO has `n` classes, with an
instance `o` of it if `withInstance`; `r` is the length of `C`'s MRO. -/
private meta def manyBases (n : Nat) (withInstance : Bool) : String :=
  s!"bs = []\nfor i in range({n - 2}):\n    class K:\n        pass\n    bs.append(K)\n\
    class C(*bs):\n    pass\n" ++ (if withInstance then "o = C()\n" else "") ++ "r = len(C.__mro__)\ndel bs\n"

/-- A Python program that runs `sys.argv[1:]` with no core dump, since the run may abort. It prints
the run's exit code on a line of its own, or `timeout` if the run didn't end within 600 seconds on
the clock and was killed, then the run's output, and it writes the run's error output to its own
error output. -/
private meta def noCore : String :=
  "import resource, subprocess, sys\n\
   try:\n    \
     r = subprocess.run(sys.argv[1:], capture_output=True, timeout=600, \
       preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CORE, (0, 0)))\n    \
     code, out, err = str(r.returncode), r.stdout, r.stderr\n\
   except subprocess.TimeoutExpired as e:\n    \
     code, out, err = 'timeout', e.stdout or b'', e.stderr or b''\n\
   sys.stdout.write(code + '\\n')\n\
   sys.stdout.flush()\n\
   sys.stdout.buffer.write(out)\n\
   sys.stdout.flush()\n\
   sys.stderr.buffer.write(err)\n"

/-- The class statements with many `__slots__` or many classes, each with the line its run's output
must hold, as CPython 3.12 gives it; all run with 8 MB. -/
private meta def classPrograms : List (String × String × String) := [
  ("a class with 100,000 slots, an instance, and a write and read of its last slot",
    "class A:\n    __slots__ = tuple(['a%d' % i for i in range(100000)])\no = A()\no.a99999 = 7\n\
    r = (len(A.__slots__), o.a99999)\n", "r = (100000, 7)"),
  ("an int in __slots__ after 50,000 names", slotsErrorOf " + [1]" "TypeError",
    "r = \"__slots__ items must be strings, not 'int'\""),
  ("a name in __slots__ that is not an identifier after 50,000 names",
    slotsErrorOf " + ['1a']" "TypeError", "r = '__slots__ must be identifiers'"),
  ("a second __dict__ in __slots__ after 50,000 names",
    slotsErrorOf " + ['__dict__', '__dict__']" "TypeError",
    "r = '__dict__ slot disallowed: we already got one'"),
  ("a class variable named by the last of 50,000 slots",
    slotsErrorOf "" "ValueError" "        a49999 = 5\n",
    "r = \"'a49999' in __slots__ conflicts with class variable\""),
  ("a chain of 300 classes, an instance and an attribute", chainOf 300, "r = (301, 1)"),
  ("a class with 300 bases", "bs = []\nfor i in range(300):\n    class K:\n        pass\n    \
    bs.append(K)\nclass C(*bs):\n    pass\nr = len(C.__mro__)\ndel bs\n", "r = 302"),
  ("a class with two bases, the first at the end of a chain of 300 classes",
    "B = object\nfor j in range(300):\n    class C(B):\n        pass\n    B = C\nclass K:\n    pass\n\
    class D(B, K):\n    pass\nr = len(D.__mro__)\n", "r = 303")]

/-- The runs of one operation over one large value, each with the native stack size (KB) it must fit
in and the line its run's output must hold. -/
private meta def stackPrograms : List (String × String × Nat × String) := [
  ("16 library operations that read all the entries of a dict of 100,000 keys", "d = {i: 0 for i in range(100000)}\nr = (len(repr(d.keys())), len(repr(d.values())), \
    len(repr(d.items())), len(str(d.values())))\nd = {i: i for i in range(100000)}\ne = {}\ne.update(d)\n\
    s = set()\ns.update(d)\nt = set()\nt.symmetric_difference_update(d)\nr = r + (len(dict(d)), len(set(d)), \
    len(frozenset(d)), len(e), len(dict.fromkeys(d)), len(str.maketrans(d)), len(s), len(t), \
    len(set(range(400005)).difference(d)), len(d.keys() - set()), len(d.items() ^ {}.items()), len({-1}.union(d)))\ndel d, e, s, t\n", 8192,
    "r = (688901, 300013, 1188902, 300013, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 300005, 100000, 100000, 100001)"),
  ("repr of a tuple of 1,000,000 members", "t = (0,) * 1000000\na = len(repr(t))\ndel t\n", 8192,
    "a = 3000000"),
  ("repr of a list of 2 ^ 20 members", "l = [0] * 1048576\na = len(repr(l))\ndel l\n", 8192,
    "a = 3145728"),
  ("repr of a dict of 2 ^ 20 entries", "d = {}\ni = 0\nwhile i < 1048576:\n    d[i] = i\n    \
    i = i + 1\na = len(repr(d))\ndel d\n", 8192, "a = 16652148"),
  ("repr of a list of exactly 2 ^ 24 characters", "l = [\"a\" * 12] * 1048576\na = len(repr(l))\n\
    del l\n", 8192, "a = 16777216"),
  ("repr of a tuple of exactly 2 ^ 24 characters", "t = (\"a\" * 12,) * 1048576\na = len(repr(t))\n\
    del t\n", 8192, "a = 16777216"),
  ("repr of a list of one str, exactly 2 ^ 24 characters", "l = [\"a\" * 16777212]\n\
    a = len(repr(l))\ndel l\n", 8192, "a = 16777216"),
  ("repr of a list of one str, one past 2 ^ 24 characters", "l = [\"a\" * 16777213]\n\
    r = repr(l)\n", 8192, "--- gap not modelled: a result longer than 2 ^ 24 characters"),
  ("repr of a dict of one entry, exactly 2 ^ 24 characters", "d = {0: \"a\" * 16777209}\n\
    a = len(repr(d))\ndel d\n", 8192, "a = 16777216"),
  ("repr of a dict of one entry, one past 2 ^ 24 characters", "d = {0: \"a\" * 16777210}\n\
    r = repr(d)\n", 8192, "--- gap not modelled: a result longer than 2 ^ 24 characters"),
  ("repr of a list that grows during its repr", "class E:\n    def __init__(self, c):\n        \
    self.c = c\n    def __repr__(self):\n        self.c.append(E(self.c))\n        \
    return \"x\" * 1000\nl = []\nl.append(E(l))\nr = repr(l)\n", 8192,
    "--- gap not modelled: a result longer than 2 ^ 24 characters"),
  ("repr of a dict that grows during its repr", "class E:\n    def __init__(self, c):\n        \
    self.c = c\n    def __repr__(self):\n        self.c[len(self.c)] = E(self.c)\n        \
    return \"x\" * 1000\nd = {}\nd[0] = E(d)\nr = repr(d)\n", 8192,
    "--- gap not modelled: a result longer than 2 ^ 24 characters"),
  ("repr of a list of 200,000 empty tuples", "a = len(repr([(), ()] * 100000))\n", 8192,
    "a = 800000"),
  ("str.join of 1,000,000 strs", "a = len(\",\".join([\"a\"] * 1000000))\n", 8192, "a = 1999999"),
  ("list of a range of 1,000,000", "l = list(range(1000000))\nn = len(l)\ndel l\n", 8192,
    "n = 1000000"),
  ("list of the items of a dict of 400,000 entries", "d = {i: i for i in range(400000)}\n\
    l = list(d.items())\nr = l[-1]\ndel d, l\n", 8192, "r = (399999, 399999)"),
  -- A class's hash depends on its address, so the hash of a union of classes stops with a gap,
  -- after it has walked all the union's arguments.
  ("hash of a union of 1,600 classes", wideUnion ++ "h = hash(u)\n", 8192,
    "--- gap hash(x) depends on an address"),
  ("sort of 20,000 scrambled pairs in 1 MB", "l = list(zip([(i * 7919) % 20011 for i in range(20000)], \
    range(20000)))\nl.sort()\na = l[0]\nb = l[-1]\ndel l\n", 1024, "b = (20010, 18980)"),
  ("sort of 200,000 pairs", "l = list(zip(range(200000, 0, -1), range(200000)))\nl.sort()\n\
    a = l[0]\ndel l\n", 8192, "a = (1, 199999)"),
  ("max of 300,000 pairs", "l = list(zip(range(300000), range(300000)))\nm = max(l)\ndel l\n", 8192,
    "m = (299999, 299999)"),
  ("index in 300,000 pairs", "l = list(zip(range(300000), range(300000)))\n\
    k = l.index((299999, 299999))\ndel l\n", 8192, "k = 299999"),
  ("== of two tuples that share their parts 19 levels deep", "t = ()\ni = 0\nwhile i < 19:\n    \
    t = (t, t)\n    i = i + 1\nr = (t,) == (t,)\ndel t\n", 8192, "r = True"),
  ("typing.Union of 500 classes", "import typing\ncs = []\nfor i in range(500):\n    class C:\n        \
    pass\n    cs.append(C)\nu = typing.Union[tuple(cs)]\nr = len(u.__args__)\ndel cs, u\n", 8192,
    "r = 500"),
  ("starred set display of 1,000,000", "s = {*range(1000000)}\nn = len(s)\ndel s\n", 8192,
    "n = 1000000"),
  ("set of a tuple of 1,000,000 members that hold an object", "class O:\n    pass\no = O()\n\
    t = (o,) * 1000000\nr = len({t})\ndel t, o\n", 8192, "r = 1"),
  ("set of a tuple of 1,000,000 members that hold an object in 1 MB", "class O:\n    pass\n\
    o = O()\nt = (o,) * 1000000\nr = len({t})\ndel t, o\n", 1024, "r = 1"),
  ("frozenset of two tuples of 1,000,000 members that hold objects in 1 MB", "class O:\n    pass\n\
    o = O()\np = O()\nt = (o,) * 1000000\nu = (p,) * 1000000\nr = len({frozenset([t, u])})\n\
    del t, u, o, p\n", 1024, "r = 1"),
  ("set of a tuple of 1,000,000 ints", "r = len({(0,) * 1000000})\n", 8192, "r = 1"),
  ("set of a tuple of 1,000,000 strs", "r = len({(\"a\",) * 1000000})\n", 8192, "r = 1"),
  ("set of a tuple of an object and 1,000,000 ints", "class O:\n    pass\no = O()\n\
    r = len({(o,) + (0,) * 1000000})\ndel o\n", 8192, "r = 1"),
  ("== of two equal tuples of 1,000,000 members that hold an object", "class O:\n    pass\n\
    o = O()\nt = (o,) * 1000000\nu = (o,) * 1000000\nr = t == u\ndel t, u, o\n", 8192, "r = True"),
  ("set of two equal tuples of 1,000,000 members that hold an object", "class O:\n    pass\n\
    o = O()\nt = (o,) * 1000000\nu = (o,) * 1000000\nr = len({t, u})\ndel t, u, o\n", 8192,
    "r = 1"),
  ("dict lookup of a tuple of 1,000,000 members that hold an object", "class O:\n    pass\n\
    o = O()\nt = (o,) * 1000000\nd = {t: 1}\nr = d[t]\ndel t, d, o\n", 8192, "r = 1"),
  ("dict write, membership and set add of a tuple of an object and 1,000,000 ints",
    "class O:\n    pass\no = O()\nt = (o,) + (0,) * 1000000\nd = {}\nd[t] = 1\ns = {t}\ns.add(t)\n\
    r = (t in s) and len(d) == 1\ndel t, d, s, o\n", 8192, "r = True"),
  ("== of two tuples of 1,000,000 equal ints", "r = (0,) * 1000000 == (0,) * 1000000\n", 8192,
    "r = True"),
  ("== of two tuples of 1,000,000 equal strs", "r = (\"a\",) * 1000000 == (\"a\",) * 1000000\n",
    8192, "r = True"),
  ("== of a tuple of 1,000,000 ints and one of floats", "r = (1,) * 1000000 == (1.0,) * 1000000\n",
    8192, "r = True"),
  ("dict key that is a tuple of 1,000,000 pairs of ints", "d = {}\n\
    d[tuple([(i, i) for i in range(1000000)])] = 1\nr = len(d)\ndel d\n", 8192, "r = 1"),
  ("set of a tuple of 1,000,000 strs in 1 MB", "r = len({(\"a\",) * 1000000})\n", 1024, "r = 1"),
  ("repr of a tuple of 1,000,000 members in 1 MB", "t = (0,) * 1000000\na = len(repr(t))\ndel t\n",
    1024, "a = 3000000"),
  -- The deepest chain of subclasses that a write to `__bases__` follows below the class.
  ("a write to the __bases__ of a class with a chain of 1,000 subclasses", "class A:\n    pass\n\
    class B:\n    pass\nclass C(A):\n    pass\nK = C\nfor i in range(1000):\n    class K(K):\n        \
    pass\nC.__bases__ = (B,)\nn = (len(K.__mro__), K.__mro__[-2] is B)\ndel K, i\n", 8192,
    "n = (1003, True)")]

/-- The slow runs, only when `SEM_SCALE` is set. -/
private meta def slowPrograms : List (String × String × Nat × String) := [
  ("15 library operations that read all the entries of a dict of 1,000,000 keys", "d = {i: 0 for i in range(1000000)}\nr = (len(repr(d.keys())), len(repr(d.values())), \
    len(repr(d.items())), len(str(d.values())))\nd = {i: i for i in range(1000000)}\ne = {}\ne.update(d)\n\
    s = set()\ns.update(d)\nt = set()\nt.symmetric_difference_update(d)\nr = r + (len(dict(d)), len(set(d)), \
    len(frozenset(d)), len(e), len(dict.fromkeys(d)), len(str.maketrans(d)), len(s), len(t), \
    len(d.keys() - set()), len(d.items() ^ {}.items()), len({-1}.union(d)))\ndel d, e, s, t\n", 8192,
    "r = (7888901, 3000013, 12888902, 3000013, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000000, 1000001)"),
  ("< of two tuples nested 8,999 deep", "a = 0\nb = 0\ni = 0\nwhile i < 8999:\n    a = (a,)\n    \
    b = (b, 1)\n    i = i + 1\nr = a < b\ndel a, b\n", 8192, "r = True"),
  ("repr of a tuple that shares its parts, of 6,291,452 characters",
    "t = ()\nfor i in range(20):\n    t = (t, t)\na = len(repr(t))\ndel t\n", 8192, "a = 6291452"),
  ("repr of a set of 1,000,000 members", "s = set(range(1000000))\na = len(repr(s))\ndel s\n", 8192,
    "a = 7888890"),
  ("str.join of the strs of 1,000,000 ints", "a = len(\",\".join([str(i) for i in range(1000000)]))\n",
    8192, "a = 6888889"),
  ("== of the keys of a dict of 400,000 entries and a set", "d = {i: i for i in range(400000)}\n\
    r = d.keys() == set(range(400000))\ndel d\n", 8192, "r = True"),
  ("^ of the items of two dicts of 400,000 entries", "d = {i: i for i in range(400000)}\n\
    e = {i: i for i in range(1, 400001)}\nr = sorted(d.items() ^ e.items())\ndel d, e\n", 8192,
    "r = [(0, 0), (400000, 400000)]"),
  ("set of the keys of a dict of 400,000 entries", "d = {i: i for i in range(400000)}\n\
    n = len(set(d.keys()))\ndel d\n", 8192, "n = 400000"),
  ("== of two unions of 1,600 classes", wideUnion ++ "v = int\nfor c in cs:\n    v = v | c\n\
    r = u == v\ndel cs, c, u, v, C\n", 8192, "r = True"),
  ("dict lookup of a union of 400 GenericAliases", "u = int\nfor i in range(400):\n    \
    u = u | list[i]\nv = int\nfor i in range(400):\n    v = v | list[i]\nd = {u: 1}\nr = d[v]\n\
    del u, v, d\n", 8192, "r = 1"),
  -- The model makes an instance of a class only at the end of a chain of at most 999 classes before
  -- `object`.
  ("a chain of 999 classes, an instance and an attribute", chainOf 999, 8192, "r = (1000, 1)")]

/-- Run `program` with `pydyn run`, under `python`'s `cpuTime`, with the native stack `stackKB`
(none: pydyn's default); fail unless it ends within 600 seconds on the clock, exits with 0, and its
output holds the line `expected`.  Returns its CPU time in ms. -/
private meta def measure (python : System.FilePath) (dir : System.FilePath) (name program : String)
    (stackKB : Option Nat) (expected : String) : IO Nat := do
  let file := dir / s!"{(name.replace " " "_").replace "," ""}.py"
  IO.FS.writeFile file program
  let env := match stackKB with
    | some kb => #[("LEAN_STACK_SIZE_KB", some (toString kb))]
    | none => #[]
  let r ← IO.Process.output
    { cmd := python.toString, args := #["-c", cpuTime, SemDiff.pydynPath.toString, "run", file.toString], env }
  let lines := r.stdout.splitOn "\n"
  let (code, ms) ← match (lines.headD "").splitOn " " with
    | ["timeout", _] => throw <| .userError s!"SemScaleTest: the {name} run didn't end within 600 \
        seconds on the clock and was killed:\n{r.stdout}{r.stderr}"
    | [c, t] => match c.toInt?, t.toNat? with
      | some code, some ms => pure (code, ms)
      | _, _ => throw <| .userError s!"SemScaleTest: no CPU time for the {name} run:\n{r.stdout}{r.stderr}"
    | _ => throw <| .userError s!"SemScaleTest: no CPU time for the {name} run:\n{r.stdout}{r.stderr}"
  unless code == 0 && (lines.drop 1).contains expected do
    throw <| .userError s!"SemScaleTest: the {name} run failed (exit {code}):\n{r.stderr}"
  return ms

/-- `measure`, which also fails if the run takes more than 30 seconds of CPU time. -/
private meta def measureLimited (python : System.FilePath) (dir : System.FilePath)
    (name program : String) (stackKB : Option Nat) (expected : String) : IO Nat := do
  let ms ← measure python dir name program stackKB expected
  if ms > 30000 then
    throw <| .userError s!"SemScaleTest: the {name} run took {ms} ms of CPU time, more than 30000"
  return ms

/-- `measure`, which also prints the run's CPU time. -/
private meta def runOne (python : System.FilePath) (dir : System.FilePath) (name program : String)
    (stackKB : Option Nat) (expected : String) : IO Nat := do
  let ms ← measure python dir name program stackKB expected
  IO.println s!"SemScaleTest: {name} {ms} ms of CPU time"
  return ms

/-- Run the named `runs` with at most `workers` at once, or one at a time with `SEM_SCALE_TIME=1`,
whose checks compare CPU times. Every run ends; then it prints the CPU times in the order of `runs`
up to the first failure, and throws that failure. Returns the CPU times. -/
private meta def runParallel (workers : Nat) (runs : Array (String × IO Nat)) : IO (Array Nat) := do
  let w := if (← IO.getEnv "SEM_SCALE_TIME") == some "1" then 1 else workers
  let results ← TraceSource.mapBounded w runs fun (_, run) => do
    try return Except.ok (← run) catch e => return (Except.error (toString e) : Except String Nat)
  let mut times := #[]
  for ((name, _), r) in runs.zip results do
    match r with
    | .ok ms =>
      IO.println s!"SemScaleTest: {name} {ms} ms of CPU time"
      times := times.push ms
    | .error e => throw <| .userError e
  return times

-- `pydyn run` parses the program with Python, so the test needs it, as the other tests do.
#eval StrataPython.withPython fun python => do
  IO.FS.withTempDir fun dir => do
    -- `<` of two tuples nested `d` deep whose members differ in size costs time quadratic in `d`, as
    -- CPython's own algorithm does: twice as deep must cost less than 6 times as long (a cubic cost
    -- gives about 8). As for the same-shape tuples, the times are compared only with
    -- `SEM_SCALE_TIME=1`.
    let deep (d : Nat) : String :=
      s!"a = 0\nb = 0\ni = 0\nwhile i < {d}:\n    a = (a,)\n    b = (b, 1)\n    i = i + 1\nr = a < b\ndel a, b\n"
    -- Each run takes at most 320 MB, so 6 at once fit in 2 GB.
    let limited := programs.toArray.map fun (name, program, expected) =>
      (name, measureLimited python dir name program none expected)
    let pairs := #[("same-shape tuples 500 deep", sameShape 500), ("same-shape tuples 1000 deep", sameShape 1000),
      ("< nested 1,000 deep", deep 1000), ("< nested 2,000 deep", deep 2000)].map fun (name, program) =>
        (name, measureLimited python dir name program none "r = True")
    let times ← runParallel 6 (limited ++ pairs)
    let [half, full, t₁, t₂] := times.toList.drop limited.size
      | throw <| .userError "SemScaleTest: no CPU times for the four runs of `<`"
    if (← IO.getEnv "SEM_SCALE_TIME") != some "1" then
      IO.println "SemScaleTest: SEM_SCALE_TIME not set; the growth of `<` is not checked."
    else if full * 2 > half * 9 then
      throw <| .userError s!"SemScaleTest: `<` of same-shape tuples took {full} ms at 1,000 deep and \
        {half} ms at 500 deep, more than 4.5 times"
    else if t₂ > 6 * t₁ then
      throw <| .userError s!"SemScaleTest: < nested 2,000 deep took {t₂} ms, more than 6 times \
        the {t₁} ms at 1,000 deep"
    -- Each run takes at most 841 MB, so 2 at once fit in 2 GB.
    discard <| runParallel 2 (stackPrograms.toArray.map fun (name, program, kb, expected) =>
      (name, measure python dir name program (some kb) expected))
    -- Each run takes at most 278 MB, so 7 at once fit in 2 GB.
    discard <| runParallel 7 (kwargsPrograms.toArray.map fun (name, program, expected) =>
      (name, measureLimited python dir name program (some 8192) expected))
    -- Each run takes at most 209 MB, so 8 at once fit in 2 GB.
    discard <| runParallel 8 (classPrograms.toArray.map fun (name, program, expected) =>
      (name, measure python dir name program (some 8192) expected))
    if (← IO.getEnv "SEM_SCALE").isSome then
      for (name, program, kb, expected) in slowPrograms do
        discard <| runOne python dir name program (some kb) expected
      -- A known limit: making an instance of a class whose MRO has 3,500 classes walks the MRO in a
      -- loop of the rules whose steps make no request, so it overflows 8 MB of native stack, and
      -- runs with pydyn's own 1 GiB. The class statement alone runs within 8 MB, so the overflow
      -- comes from making the instance. The class statement also takes native stack for each class
      -- of the MRO, so 3,500 lies between the sizes where either run with 8 MB would change: with
      -- 8 MB, the instance overflows after fewer than 3,000 classes, and the class statement alone
      -- overflows at about 4,000.
      discard <| runOne python dir "an instance of a class whose MRO has 3,500 classes"
        (manyBases 3500 true) none "r = 3500"
      let run8 (file program : String) : IO IO.Process.Output := do
        IO.FS.writeFile (dir / file) program
        IO.Process.output
          { cmd := python.toString, args := #["-c", noCore, SemDiff.pydynPath.toString, "run",
              (dir / file).toString], env := #[("LEAN_STACK_SIZE_KB", some "8192")] }
      let c ← run8 "mro_class_8mb.py" (manyBases 3500 false)
      unless c.stdout.startsWith "0\n" && (c.stdout.splitOn "\n").contains "r = 3500" do
        throw <| .userError s!"SemScaleTest: the class statement of a class whose MRO has 3,500 \
          classes did not run with 8 MB of native stack, so the check of the instance can't tell \
          where it overflows:\n{c.stdout}{c.stderr}"
      let r ← run8 "mro_instance_8mb.py" (manyBases 3500 true)
      if r.stdout.startsWith "timeout\n" then
        throw <| .userError s!"SemScaleTest: the instance of a class whose MRO has 3,500 classes \
          didn't end within 600 seconds on the clock with 8 MB of native stack:\n{r.stderr}"
      unless !r.stdout.startsWith "0\n" && (r.stderr.splitOn "Stack overflow detected").length > 1 do
        throw <| .userError s!"SemScaleTest: the instance of a class whose MRO has 3,500 classes did \
          not overflow 8 MB of native stack. Update the known limit in docs/PythonToDyn.md §13.6 or \
          this check:\n{r.stdout}{r.stderr}"
    else
      IO.println "SemScaleTest: SEM_SCALE not set; the slow runs are skipped."

end StrataPython.SemScaleTest
