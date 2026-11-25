"""Run programs under CPython 3.12 and print each type of the values that they make which a
model-free program's type set lacks: the types that the file after `--known` lists, e.g. the
admission pass's `baseTypeSet`, or else those of its table of types (`cpython_inventory.py`) but
`bytearray`, `memoryview`, `ImportError` and `ModuleNotFoundError`, which join a program's set
only under a condition (`conditionalTypes`).

    python3.12 StrataPythonTest/Admission/inventory_coverage.py [--known FILE] PROGRAM...

A program is a `.py` file, or a directory: its `main.py`, or else each of its top-level modules,
runs as `__main__` with the directory first on `sys.path`. Then each module of the program that no
such run ran, e.g. one that `main.py` doesn't import, or a module of a package in a directory
without a top-level module, runs by an import of it: a package's `__init__` is imported, and any
other module runs as `__main__` by its dotted name. A module that still didn't run is reported.
Each run is made twice, with one hash seed: once plain, and once traced. In the traced run, each
module of the program is compiled so that every expression that it evaluates for a value passes its
value to a recorder, also one that it binds to no name, e.g. the slice of `print(slice(1, 2))`. A
subtree of constants only, whose value is a literal's, and the tuple display of a % whose format is
constant stay as they are, so that CPython 3.12 still rewrites `"%s %s" % (a, b)` into a format that
formats `a` before it evaluates `b`. A trace function also records every local and global of a frame
of the program's own files at each line, e.g. the targets of an unpacking, each value that a
function's frame returns or yields, and each exception and its traceback. Both look one level into
containers, at most 50 elements each. A value of a class that the program defines, a class itself, a
module and a dunder global are left out: the member rules decide them otherwise. So is what a class
body's frame returns, the cell of `__class__`, which only `type.__new__` gets.

The instruments' frames sit only on top of the program's, so the traced run gets room for them
above CPython's recursion limit, and its trace function raises RecursionError where the plain run
raises it: at a frame, not an instrument's, for which the limit leaves no room. So the traced run
gets as deep as the plain run, e.g. into a recursion close to the limit, and stops where it stops.
CPython then removes the trace function. An admitted program that the gate runs can't change the
limit or read it: the gate runs no program with PySpec models, and the pass rejects `import sys`
without a model of `sys` (`unmodelled-module`), and `sys.setrecursionlimit` with one, also under
another module's name (`introspection`).

Prints one line `PROGRAM: TYPE` per missing type, and one line `PROGRAM: ...` for each of these:
a run in which no frame of the script ran (a file that can't be read or compiled, or a run that
fails before the script's first line); a traced run that ends differently from the plain run (it
finishes in one and raises in the other, raises another exception class, or prints other output,
but for object addresses, and for ids in a program that calls `id`); a traced run whose trace
function CPython removed, unless both runs end with an uncaught RecursionError, in the traced run
the trace function's, that passed through the same frames of the program's own files, at the same
lines, outermost first and a recursion's repeated frame once, and the recorder got no value after
the trace function stopped; and a traced run that may raise RecursionError where the plain run
doesn't, or not where it does: it raises another RecursionError, e.g. at CPython's limit of C
recursion or when the instruments' room runs out, or it makes a generator, which runs a frame that
the trace function doesn't see, where the limit leaves no room. A module of a directory program
that no earlier run ran, e.g. one that `main.py` doesn't import, gets a run of its own, by an
import of it, with the same lines. Exits with 1 if it prints a line.

It sees only the values of the runs that it makes, and not all of those. AdmissionTest gives it no
program with PySpec models, whose libraries CPython lacks. It doesn't see a value inside a
container deeper than one level or past its 50th element, e.g. the slice of
`list(map(list, [map(slice, [1])]))`, nor a value that only code outside the program's files makes
and that no expression that the program evaluates, no local and no container within those bounds
holds, e.g. the slice of `any(map(slice, [1]))`. Nor does it see such a value that the program holds
only in a local that it rebinds before the frame's next line, call, return or exception event,
e.g. `for t in map(slice, [1]): t = 0` on one line. It doesn't compare the paths of the two runs
either: a branch that depends on an object's address, e.g. through `id`, an identity hash or the
order of a set of program objects, may go one way in the plain run and another in the traced run,
whose instruments make objects too, while both print the same. Nor does it check the types of a
program that reads attributes by computed names (`reads_by_computed_name`), which may make a value
of any type.
"""
import ast
import json
import os
import re
import subprocess
import sys
import tempfile

TRACER = r'''
import ast, builtins, importlib.machinery, inspect, itertools, json, os, runpy, sys, types
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(sys.argv[1])))
import cpython_inventory as inv
root = os.path.abspath(sys.argv[2])
script = os.path.abspath(sys.argv[3])
result_file = sys.argv[4]
# A plain run makes the same run without the recorder and the trace function, to compare with.
traced = sys.argv[5] == "traced"
# How the script runs: as `__main__`, or by importing it as a module of the program (`import`), for
# a module that no other run of the program imports.
by_import = sys.argv[6] == "import"
seen = set()
# The files of the program whose frames the traced run ran.
files_run = set()
# Whether a frame of the script itself ran, and whether the trace function was still set when the
# run ended: CPython removes it when it raises.
started = False
tracing = traced
# The frames of the program and of the libraries that it calls count towards CPython's recursion
# limit in both runs. The instruments' frames sit only on top of them, so the traced run gets room
# for these above the limit, and the trace function raises the RecursionError where the plain run
# raises it: at a frame, not an instrument's, for which the limit leaves no room. `own` is that
# error and `refused` the frame that it refuses. `foreign` is whether the traced run may raise
# RecursionError where the plain run doesn't, or not where it does: it raised another one, e.g. when
# the instruments' room runs out or at CPython's limit of C recursion, or it made a generator where
# the limit leaves no room.
limit = sys.getrecursionlimit()
if traced:
    sys.setrecursionlimit(limit + 100)
own = None
refused = None
foreign = False
# The depth of each frame that the plain run has too, from its "call" event to its "return" event,
# and how many instruments run: a frame that one of them calls isn't the plain run's.
depths = {}
nesting = 0
# Whether the recorder got a value after CPython removed the trace function.
after_stop = False


def program_class(t):
    module = sys.modules.get(getattr(t, "__module__", None))
    path = getattr(module, "__file__", None) or ""
    return t.__module__ == "__main__" or (bool(path) and os.path.abspath(path).startswith(root + os.sep))


def note(v, depth=0):
    t = type(v)
    if isinstance(v, types.ModuleType) or isinstance(v, type) or program_class(t):
        return
    seen.add(inv.key(t))
    if depth < 1 and isinstance(v, (list, tuple, set, frozenset)):
        for x in itertools.islice(v, 50):
            note(x, depth + 1)
    elif depth < 1 and isinstance(v, dict):
        for k, x in itertools.islice(v.items(), 50):
            note(k, depth + 1)
            note(x, depth + 1)


def record(v):
    global foreign, nesting, after_stop
    nesting += 1
    try:
        after_stop = after_stop or sys.gettrace() is None
        # Making a generator runs a frame without a "call" event, so the trace function can't
        # refuse it where the plain run, which has no room for that frame, raises RecursionError.
        if isinstance(v, types.GeneratorType):
            foreign = foreign or stack_depth(sys._getframe(1)) + 1 > limit
        note(v)
    finally:
        nesting -= 1
    return v


# The nodes of a subtree of constants only, e.g. ("%s %s",)[0], which the compiler folds into a
# literal's value.
CONSTANT_NODES = (ast.Constant, ast.Tuple, ast.List, ast.Set, ast.BinOp, ast.UnaryOp, ast.Subscript,
                  ast.Slice, ast.expr_context, ast.operator, ast.unaryop)


def constant_only(node):
    return all(isinstance(n, CONSTANT_NODES) for n in ast.walk(node))


class Wrap(ast.NodeTransformer):
    # Every expression that the program evaluates for its value, also one that it binds to no name,
    # e.g. the slice in print(slice(1, 2)), passes through record. A target, a starred argument,
    # a slice and an f-string's own parts stay as they are, since they can't stand in a call. So
    # does a subtree of constants only, whose value is a literal's, and the tuple display of a
    # % whose format is constant, so that the compiler still rewrites them as it does in a plain
    # run: "%s %s" % (a, b) formats a before it evaluates b.
    def generic_visit(self, node):
        if isinstance(node, ast.expr) and constant_only(node):
            return node
        super().generic_visit(node)
        return self.wrap(node)

    def wrap(self, node):
        if (isinstance(node, ast.expr) and not isinstance(node, (ast.Starred, ast.Slice,
                ast.FormattedValue)) and isinstance(getattr(node, "ctx", ast.Load()), ast.Load)):
            return ast.copy_location(
                ast.Call(ast.Name("__inventory_record__", ast.Load()), [node], []), node)
        return node

    def visit_BinOp(self, node):
        if constant_only(node):
            return node
        node.left = self.visit(node.left)
        if (isinstance(node.op, ast.Mod) and isinstance(node.right, ast.Tuple)
                and constant_only(node.left)):
            node.right.elts = [self.visit(e) for e in node.right.elts]
        else:
            node.right = self.visit(node.right)
        return self.wrap(node)

    def visit_JoinedStr(self, node):
        for part in node.values:
            if isinstance(part, ast.FormattedValue):
                part.value = self.visit(part.value)
                if part.format_spec is not None:
                    self.visit_JoinedStr(part.format_spec)
        return node

    def visit_Expr(self, node):
        # A string statement, e.g. a docstring, keeps its meaning.
        if isinstance(node.value, ast.Constant):
            return node
        node.value = self.visit(node.value)
        return node


def instrumented(tree):
    global nesting
    nesting += 1
    try:
        return ast.fix_missing_locations(Wrap().visit(tree))
    finally:
        nesting -= 1


def compiled(source, path):
    tree = ast.parse(source, path)
    if traced:
        tree = instrumented(tree)
    return compile(tree, path, "exec", dont_inherit=True)


class WrappingLoader(importlib.machinery.SourceFileLoader):
    def get_code(self, fullname):
        path = self.get_filename(fullname)
        with open(path, "rb") as handle:
            return compiled(handle.read(), path)


def hook(entry):
    entry = os.path.abspath(entry or ".")
    if entry == root or entry.startswith(root + os.sep):
        return importlib.machinery.FileFinder(entry, (WrappingLoader, [".py"]))
    raise ImportError


def ours(frame):
    f = frame.f_code.co_filename
    return (not f.startswith("<") and os.path.abspath(f).startswith(root + os.sep)
            and os.path.abspath(f) != os.path.abspath(inv.__file__))


#: The instruments that the program calls, or that the traced run's import of a module of the
#: program calls: every frame that the plain run lacks is one of theirs or one that they call.
INSTRUMENTS = {record.__code__, instrumented.__code__}


def stack_depth(frame):
    """The number of frames on `frame`'s stack, `frame` included: kept for a frame that the trace
    function saw start, and counted once for the frames below the program's first one."""
    n = depths.get(frame)
    if n is None:
        n = 0
        while frame is not None:
            n += 1
            frame = frame.f_back
    return n


def untraced(frame, event, arg):
    # A frame of a library: only its end matters, which takes it off `depths`.
    if event == "return":
        depths.pop(frame, None)
    return untraced


def trace(frame, event, arg):
    global started, own, refused, foreign
    if event == "call":
        if nesting or frame.f_code in INSTRUMENTS:
            return None
        n = stack_depth(frame.f_back) + 1
        if n > limit:
            own = RecursionError("maximum recursion depth exceeded")
            refused = frame
            raise own
        depths[frame] = n
        if not ours(frame):
            frame.f_trace_lines = False
            return untraced
    started = started or os.path.abspath(frame.f_code.co_filename) == script
    files_run.add(os.path.abspath(frame.f_code.co_filename))
    for n, v in list(frame.f_locals.items()):
        if not (n.startswith("__") and n.endswith("__")):
            note(v)
    if event == "return":
        depths.pop(frame, None)
        # Only a function's frame returns or yields a value that the program sees: a class body's
        # returns the cell of `__class__` to `type.__new__`, and a module's returns None.
        if frame.f_code.co_flags & inspect.CO_OPTIMIZED:
            note(arg)
    elif event == "exception":
        foreign = foreign or (isinstance(arg[1], RecursionError) and arg[1] is not own)
        note(arg[1])
        note(arg[2])
    return trace


builtins.__inventory_record__ = record
sys.path_hooks.insert(0, hook)
sys.path_importer_cache.clear()
sys.path[0] = root
os.chdir(root)
error = None
uncaught = None
# Whether the uncaught exception is `own`.
uncaught_own = False
# Where the uncaught exception was raised: the frames of the program's own files that it passed
# through, as (file, function, line), outermost first, and a frame that repeats the one before it,
# as a recursion's do, once.
where = []
loaded = False
try:
    if by_import:
        # The module's dotted name, from its path below the root: a package's `__init__` is the
        # package itself, which is imported, and any other module runs as `__main__`, so that its
        # relative imports resolve.
        parts = os.path.relpath(script, root)[:-len(".py")].split(os.sep)
        package = parts[-1] == "__init__"
        name = ".".join(parts[:-1] if package else parts)
        loaded = True
        if traced:
            sys.settrace(trace)
        try:
            if package:
                importlib.import_module(name)
            else:
                runpy.run_module(name, run_name="__main__", alter_sys=True)
        finally:
            if traced:
                tracing = sys.gettrace() is trace
            sys.settrace(None)
    else:
        with open(script, "rb") as handle:
            code = compiled(handle.read(), script)
        main = types.ModuleType("__main__")
        main.__file__ = script
        main.__cached__ = None
        sys.modules["__main__"] = main
        loaded = True
        if traced:
            sys.settrace(trace)
        try:
            exec(code, main.__dict__)
        finally:
            if traced:
                tracing = sys.gettrace() is trace
            sys.settrace(None)
except BaseException as e:  # noqa: BLE001 - the program may raise anything
    error = f"{type(e).__name__}: {e}"
    uncaught = type(e).__name__
    uncaught_own = e is own
    tb = e.__traceback__
    while tb is not None:
        if ours(tb.tb_frame) and tb.tb_frame is not refused:
            place = [os.path.abspath(tb.tb_frame.f_code.co_filename), tb.tb_frame.f_code.co_name,
                     tb.tb_lineno]
            if not where or where[-1] != place:
                where.append(place)
        tb = tb.tb_next
sys.stdout.flush()
# An exception before the script's first frame is a failure to load it, not one that it raised.
ran = started if traced else loaded
with open(result_file, "w") as handle:
    json.dump({"types": sorted(seen), "files": sorted(files_run), "ran": ran,
               "error": None if ran else error,
               "uncaught": uncaught, "own": uncaught_own, "where": where, "tracing": tracing,
               "foreign": foreign, "after_stop": after_stop}, handle)
'''

def runs(path: str) -> list[tuple[str, str]]:
    """The (root, script) pairs that the program `path` runs, as absolute paths: the tracer changes
    into the root before it runs the script."""
    path = os.path.abspath(path)
    if os.path.isdir(path):
        main = os.path.join(path, "main.py")
        if os.path.exists(main):
            return [(path, main)]
        return [(path, os.path.join(path, f)) for f in sorted(os.listdir(path)) if f.endswith(".py")]
    return [(os.path.dirname(path), path)]


#: An object's address in a run's output, as repr shows it, which differs between two runs.
ADDRESS = re.compile(r"0x[0-9a-fA-F]+")

#: An object's id in a run's output, a number of 12 digits or more, in a program that calls `id`.
DECIMAL_ID = re.compile(r"\b[0-9]{12,}\b")


def run(here, program, root, script, mode, tmp, how="main"):
    """The stdout of a run of `script` and what it found, or why there is none: a run as `__main__`,
    or, with `how` "import", an import of `script` as a module of the program. Both runs hash with
    one seed, so that they iterate a set of strs in one order: `-s -P` and an environment without
    the `PYTHON` variables but `PYTHONHASHSEED` isolate them as `-I` would, which ignores it."""
    result_file = os.path.join(tmp, f"{mode}.json")
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")}
    env["PYTHONHASHSEED"] = "0"
    try:
        out = subprocess.run([sys.executable, "-s", "-P", "-c", TRACER, here, root, script,
                              result_file, mode, how], capture_output=True, text=True, timeout=60,
                             stdin=subprocess.DEVNULL, env=env)
    except subprocess.TimeoutExpired:
        return "timed out"
    if not os.path.exists(result_file):
        return f"the {mode} run printed nothing ({out.stderr.strip()[-200:]})"
    stdout = ADDRESS.sub("<address>", out.stdout)
    if calls_id(program):
        stdout = DECIMAL_ID.sub("<id>", stdout)
    with open(result_file) as handle:
        return stdout, json.load(handle)


def program_trees(program):
    """The parsed modules of `program`, a `.py` file or a directory of modules."""
    path = os.path.abspath(program)
    files = [path] if not os.path.isdir(path) else [
        os.path.join(d, f) for d, _, fs in os.walk(path) for f in fs if f.endswith(".py")]
    trees = []
    for file in files:
        try:
            with open(file, "rb") as handle:
                trees.append(ast.parse(handle.read(), file))
        except (OSError, SyntaxError, ValueError):
            pass
    return trees


def calls_id(program):
    """Whether a module of `program` calls `id`, whose results differ between two runs."""
    return any(isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
               and node.func.id == "id"
               for tree in program_trees(program) for node in ast.walk(tree))


def reads_by_computed_name(program):
    """Whether a module of `program` reads an attribute by a computed name, as the member rules see
    it (`attrCall?` in `StrataPython/Admission/Basic.lean`): a call of `getattr` that doesn't pass
    its receiver and a string literal as its first two arguments, neither of them starred, whatever
    its later arguments and keywords, so `getattr(o, "n", *rest)` names `n`. Such a read may give a
    value of any type, and what the rules claim about it rests on `computed-attribute-name`
    (`baseTypeSet` in `StrataPython/Admission/Builtins.lean`), so the program's types aren't
    checked."""
    for tree in program_trees(program):
        for node in ast.walk(tree):
            if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                    and node.func.id == "getattr"):
                first_two = node.args[:2]
                literal = (len(first_two) == 2
                           and not any(isinstance(a, ast.Starred) for a in first_two)
                           and isinstance(first_two[1], ast.Constant)
                           and isinstance(first_two[1].value, str))
                if not literal:
                    return True
    return False


#: The types of the table that join a program's type set only under a condition
#: (`conditionalTypes` in `StrataPython/Admission/Builtins.lean`). A model-free program's set has
#: `bytearray` and `memoryview` never, and `ImportError` only when one of its imports may fail.
CONDITIONAL = {"bytearray", "memoryview", "ImportError", "ModuleNotFoundError"}


def module_files(program):
    """The modules of the directory `program`, as absolute paths: every `.py` file in it, in its
    packages too."""
    path = os.path.abspath(program)
    return sorted(os.path.join(d, f) for d, _, fs in os.walk(path) for f in fs if f.endswith(".py"))


def check_run(program, root, script, how, here, known, missing):
    """Run `script` plain and traced, add what the runs show to `missing`, and give the program's
    files whose frames the traced run ran."""
    name = os.path.relpath(script, root) if how == "import" else os.path.basename(script)
    with tempfile.TemporaryDirectory() as tmp:
        plain = run(here, program, root, script, "plain", tmp, how)
        traced = run(here, program, root, script, "traced", tmp, how)
    if isinstance(traced, str) or isinstance(plain, str):
        missing.append(f"{program}: {traced if isinstance(traced, str) else plain}")
        return set()
    (plain_out, plain_result), (traced_out, result) = plain, traced
    if not result["ran"]:
        missing.append(f"{program}: no frame of {name} ran ({result['error']})")
        return set()
    # The instrumented run must be the same run: the same end and the same output.
    if (plain_result["uncaught"], plain_out) != (result["uncaught"], traced_out):
        missing.append(f"{program}: the traced run of {name} ends differently from the "
                       f"plain run ({plain_result['uncaught'] or 'normally'} and "
                       f"{result['uncaught'] or 'normally'}"
                       f"{'' if plain_out == traced_out else ', other output'})")
    # CPython removed the trace function, so the trace missed what came after, unless both
    # runs end there: with an uncaught RecursionError, the trace function's own in the
    # traced run, raised at the same place, and with no value recorded after it.
    both_recursion = (plain_result["uncaught"] == result["uncaught"] == "RecursionError"
                      and result["own"] and plain_result["where"] == result["where"]
                      and not result["after_stop"])
    if not result["tracing"] and not both_recursion:
        missing.append(f"{program}: the trace of {name} stopped before the run ended")
    if result["foreign"]:
        missing.append(f"{program}: the traced run of {name} may raise RecursionError "
                       f"where the plain run doesn't, or not where it does")
    if not reads_by_computed_name(program):
        for k in result["types"]:
            if k not in known:
                missing.append(f"{program}: {k}")
    return set(result["files"])


def main() -> int:
    here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cpython_inventory.py")
    sys.path.insert(0, os.path.dirname(here))
    import cpython_inventory as inv
    args = sys.argv[1:]
    # The types that a program's values may have: the lines of the file after `--known`, or else
    # the table's types but the conditional ones.
    if args[:1] == ["--known"]:
        with open(args[1]) as handle:
            known = {line.strip() for line in handle if line.strip()}
        args = args[2:]
    else:
        known = set(inv.all_keys()) - CONDITIONAL
    missing = []
    for program in args:
        files = set()
        for root, script in runs(program):
            files |= check_run(program, root, script, "main", here, known, missing)
        # A module of a directory that no run of the program ran, e.g. one that `main.py` doesn't
        # import, or a module of a package in a directory without a top-level module, runs by an
        # import of it, and a run in which no frame of it ran is reported as such. A file
        # program's one run is its module's.
        if not os.path.isdir(program):
            continue
        root = os.path.abspath(program)
        for module in module_files(program):
            if module not in files:
                files |= check_run(program, root, module, "import", here, known, missing)
    for m in missing:
        print(m)
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main())
