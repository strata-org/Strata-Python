#!/usr/bin/env python3
"""Check PyLate v0's outcome of single builtin operations against CPython 3.12, one statement at
a time, across many kinds of values.

The validity gate compares a whole case with CPython's run, so a raise that PyLate v0 misses for
one value can hide behind the same site's raise for another value, e.g. a function called once
with `("a",)` and once with `()` in `"%d" % t`. This gate takes each operation alone, with one
value: each statement sits in its own function, which PyLate v0 analyses on its own (it has no
parameters), and CPython runs it once. Its operands are bound to variables before the `try`
around it, e.g. `v = [1]` and then `try: r = len(v)`, so that a raise while computing an operand
can't pass for the statement's own. Then:

  ok      when CPython succeeds, PyLate v0 must reach the statement after it;
  raise   when CPython raises E, the site at that line must have E among its errors, and
          PyLate v0 must reach the handler `except E` around the statement.

The operations are the review's: calls of builtins and methods, %-formatting, comparisons,
membership, unary operators, and `for` loops, comprehensions and unpacking over each value. A program that PyLate v0's reader refuses is split until each
admitted function is checked; a refused operation is not a finding.

    python3.12 StrataPython/Admission/PyLateV0/harness/gates/statement_oracle.py [--jobs N]
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import subprocess
import sys
import tempfile

import sys as _sys, os as _os
_sys.path.insert(0, _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))
import paths
paths.on_path()

#: `Z` is a complex number, computed because complex literals are outside the subset.
PRELUDE = ["Z = (-1.0) ** 0.5", "if not isinstance(Z, complex):", "    Z = None"]

VALUES = ["0", "-1", "10 ** 400", "10 ** 5000", "True", "1.5", "1e308", "Z", '""', '"ab"', '"12"',
          '"1" * 5000', '" 7 "', '"1.5"', '"inf"', '"nan"', "[]", "[1]", '["a"]', "[[1]]", "()",
          "(1,)", '("a", 1)', "{}", '{"a": 1}', "set()", "{1}", "None", "range(3)",
          "range(10 ** 400)", '{"a": 1}.keys()', '{"a": 1}.items()', '{"a": 1}.values()',
          "1e308 * 10", "(1e308 * 10) - (1e308 * 10)", "[(1, 2)]", '[("a", 1)]', "[[1, 2]]",
          '["ab"]', "[1, 2, 3]", '"ab".encode()', '"".encode()', '"ab".encode()[0]']

#: Operations on one value, as `str.format` templates: `{}` is the value, in parentheses.
CALLS = [
    # builtins
    "len({})", "str({})", "repr({})", "list({})", "tuple({})", "set({})", "dict({})", "iter({})",
    "next(iter({}))", "range({})", "print({})", "isinstance({}, int)", "range(0, {})",
    "range(0, 3, {})", "str({}, 'utf-8')", "dict(a={})", "isinstance(1, {})",
    "list({}).append(1)", "next({})", "next({}, 1)",
    # subscripts, attributes and methods
    "{}[0]", "{}[-1]", "{}[\"a\"]", "{}[True]", "{}[10 ** 400]", "{}[1.5]", "{}[None]",
    "{}[[1]]", "{}[(1,)]", "{}.real", "{}.imag", "{}.start", "{}.real()", "{}.start()",
    "{}.numerator", "{}.denominator", "{}.conjugate()", "{}.is_integer()", "{}.bit_length()",
    "{}.count(1)", "{}.index(1)", "{}.keys()", "{}.get(1)", "{}.copy()", "{}.isdisjoint([])",
    "{}.mapping", "{}.__class__", "{}.__len__()", "{}.split()", "{}.join([])", "{}.join([1])",
    "{}.encode()", "{}.upper()", "{}.format(1)", "{}.pop()", "{}.append(1)", "{}.sort()",
    "{}.add([1])", "{}.update([(1, 2)])", "{}.setdefault([1])", "{}.fromkeys([1])", "{}.hex()",
    "[1][{}]", "(1,)[{}]", "{{1: 2}}[{}]", '"ab"[{}]', "range(3)[{}]", "{{1}} | {}",
    "[1, 2] * {}", "{{\"a\": 1}}.get({})", "{{\"a\": 1}}.pop({})", "{{1}}.remove({})",
    "{{1}}.discard({})", "[1].remove({})", "[1].index({})", "(1,).index({})", '"ab".index({})',
    '"ab".split({})', '"ab".find({})', '"ab".startswith({})', '"ab".join({})', '"ab".count({})',
    '"%s".format({})',
    # bytes methods, and the bounds of str searches
    '"ab".encode().count({})', '"ab".encode().find({})', '"ab".encode().index({})',
    '"ab".encode().startswith({})', '"ab".encode().replace({}, "x".encode())',
    '"ab".encode().strip({})', '"ab".encode().split({})', '"ab".encode().join({})',
    '"ab".encode().removeprefix({})', '"ab".encode().ljust(3, {})',
    '"ab".encode().translate({})', '"ab".encode().translate(None, {})',
    '"ab".encode().decode({})', '"ab".encode().find("a".encode(), {})',
    '"ab".find("a", {})', '"ab".count("a", 0, {})', '"ab".startswith("a", {})',
    '"ab".index("a", {})', "{{}}.pop({}, 0)", "{{1: 2}}.pop({}, 0)", "{{}}.pop({})",
    "{{}}.fromkeys({})", "dict.fromkeys({})",
    # builtins that take a length hint of their argument or build a sequence of it
    "[].extend({})", "list(iter({}))", "tuple(iter({}))", "print(*{})", "{{}}.update({})",
    "set().update({})", "bytearray({})", "bytes({})", "sorted({})", "reversed({})",
    "list(reversed({}))", "enumerate({})", "zip({})", "sum({})", "min({})", "max({})",
    '"".join({})',
    # %-formatting
    '"" % {}', '"ab" % {}', '"%d" % {}', '"%s" % {}', '"%r" % {}', '"%(a)s" % {}', '"%(a)d" % {}',
    '"%s %s" % {}', '"%" % {}', '"%c" % {}', '"%x" % {}', '"%f" % {}', '"%i" % {}', '"%.2f" % {}',
    '"%*d" % {}', '"%a" % {}', '"%%" % {}', '"%5s" % {}',
    # unary operators
    "-{}", "+{}", "~{}", "not {}",
]

#: Statements over one value `v`: iteration, unpacking, and stores and deletions through an
#: index. Each is a list of lines.
LOOPS = [
    ["for x in v:", "    pass"], ["r = [x for x in v]"], ["r = {x for x in v}"],
    ["r = {x: 1 for x in v}"], ["a, b = v"], ["a, *b = v"], ["r = [*v]"], ["r = (*v,)"],
    ["r = {*v}"], ["r = {**v}"], ["r = print(*v)"], ["r = dict(**v)"],
    # stores and deletions through an index
    ["v[0] = 1"], ["v[-1] = 1"], ["v[10 ** 400] = 1"], ["v[1.5] = 1"], ["v[\"a\"] = 1"],
    ["del v[0]"], ["del v[10 ** 400]"],
]

#: The values of the binary operations, a few of each kind.
PAIR_VALUES = ["0", "1", "10 ** 400", "True", "1.5", "1e308", "Z", '""', '"ab"', '"%d"', '"%s"',
               '"%(a)s"', '"%s %s"', '"%"', '"%c"', '"%r"', "[]", "[1]", '["a"]', "[[1]]", "()",
               "(1,)", '("a",)', "(1, 2)", "([1],)", "{}", '{"a": 1}', '{"a": [1]}', "set()",
               "{1}", "None", "range(3)", '{"a": 1}.keys()', '{"a": 1}.items()',
               '{"a": 1}.values()', '"ab".encode()']
BINARY = ["==", "!=", "<", "<=", ">", ">=", "in", "not in", "%"]

#: CPython's outcome of each expression, in a child with limits, so that a huge result can't
#: take the machine down.
CHILD = """
import io, json, resource, signal, sys
resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))
def timeout(*_):
    raise TimeoutError
signal.signal(signal.SIGALRM, timeout)
Z = (-1.0) ** 0.5
out = []
for binds, stmt in json.load(sys.stdin):
    # What a statement prints is dropped. A timeout is the statement's outcome, also when it
    # arrives while the outcome is being recorded. An operand that fails is "BindError".
    sys.stdout = io.StringIO()
    outcome = "TimeoutError"
    scope = {"Z": Z}
    try:
        try:
            signal.alarm(3)
            try:
                for name, src in binds:
                    scope[name] = eval(src, scope)
            except BaseException:
                outcome = "BindError"
                raise
            exec(stmt, scope)
            outcome = None
        except BaseException as e:
            if outcome != "BindError":
                outcome = type(e).__name__
        finally:
            signal.alarm(0)
    except TimeoutError:
        outcome = "TimeoutError"
    out.append(outcome)
sys.stdout = sys.__stdout__
print(json.dumps(out))
"""

PER_FILE = 300


#: A statement: its operands, as (name, expression) pairs, and its lines.
Statement = tuple[tuple[tuple[str, str], ...], tuple[str, ...]]


#: Calls that CPython runs without end, in C code that no alarm interrupts, on a huge range.
ENDLESS = {"sum({})", "min({})", "max({})", "set({})", "{{}}.fromkeys({})", "dict.fromkeys({})",
           "set().update({})", "{{}}.update({})"}


def statements() -> list[Statement]:
    items: list[Statement] = [((("v", v),), ("r = " + call.format("v"),))
                              for call in CALLS for v in VALUES
                              if not (call in ENDLESS and v == "range(10 ** 400)")]
    items += [((("v", v),), tuple(loop)) for loop in LOOPS for v in VALUES]
    items += [((("a", a), ("b", b)), (f"r = a {op} b",)) for op in BINARY
              for a in PAIR_VALUES for b in PAIR_VALUES if op != "%" or a.startswith('"')]
    return items


def label(item: Statement) -> str:
    binds, stmt = item
    return "; ".join([f"{n} = {e}" for n, e in binds] + [" / ".join(stmt)])


def concrete(items: list[Statement]) -> list[str | None]:
    payload = [[list(binds), "\n".join(stmt)] for binds, stmt in items]
    p = subprocess.run([sys.executable, "-I", "-W", "ignore", "-c", CHILD],
                       input=json.dumps(payload), capture_output=True, text=True)
    if p.returncode != 0 or not p.stdout:
        sys.exit(f"the CPython child failed (exit {p.returncode}): {p.stderr[-2000:]}")
    return json.loads(p.stdout)


def program(items: list[tuple[Statement, str | None]]) -> tuple[str, list[tuple[str, int, int, int]]]:
    """One function per statement, with its operands bound first, then the statement in `try`,
    with a handler for the exception that CPython raises: the program's source and, per
    statement, its first line, the line of the statement after it, and the line of the handler's
    body (0 when CPython succeeds)."""
    lines: list[str] = []
    sites = []
    for i, ((binds, stmt), outcome) in enumerate(items):
        lines.append(f"def f{i}() -> None:")
        lines += ["    " + l for l in PRELUDE]
        lines += [f"    {name} = {src}" for name, src in binds]
        lines.append("    try:")
        line = len(lines) + 1
        lines += ["        " + l for l in stmt]
        after = len(lines) + 1
        lines.append("        ok = 1")
        handler = 0
        if outcome is not None:
            lines.append(f"    except {outcome}:")
            lines.append("        hit = 1")
            handler = len(lines)
        lines.append("    except BaseException:")
        lines.append("        pass")
        lines.append("")
        lines.append("")
        sites.append((label((binds, stmt)), line, after, handler))
    return "\n".join(lines) + "\n", sites


def analyse(directory: str, name: str,
            items: list[tuple[Statement, str | None]]) -> tuple[dict | None, list]:
    source, sites = program(items)
    path = os.path.join(directory, name + ".py")
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(source)
    ast = paths.make_analyzer_input(path, os.path.join(directory, name))
    log_path = os.path.join(directory, name + ".log.json")
    subprocess.run([paths.PYLATE, ast, "--src", path, "--policy", "audit", "-o", log_path],
                   check=True, capture_output=True)
    with open(log_path, encoding="utf-8") as handle:
        return json.load(handle), sites


def check_chunk(job: tuple[int, list[tuple[Statement, str | None]]]) -> list[str]:
    index, chunk = job
    problems = []
    with tempfile.TemporaryDirectory() as directory:
        todo = [chunk]
        part = 0
        while todo:
            items = todo.pop()
            part += 1
            log, sites = analyse(directory, f"s{index}_{part}", items)
            if log["status"] != "accepted":
                # Drop the functions with a refused construct, and check the others.
                bad = {v["line"] for v in log.get("violations", [])}
                kept = [item for item, (_, line, _, handler) in zip(items, sites)
                        if not any(line - len(PRELUDE) - 4 <= b <= max(line + 2, handler)
                                   for b in bad)]
                if bad and len(kept) < len(items):
                    if kept:
                        todo.append(kept)
                elif len(items) > 1:
                    todo += [items[: len(items) // 2], items[len(items) // 2:]]
                continue
            reached = {point["line"] for point in log["points"].values()}
            errors: dict[int, set[str]] = {}
            for residual in log["residuals"].values():
                for error in residual["errors"]:
                    cls = error.partition(" -> ")[2].strip().removeprefix("abort ")
                    errors.setdefault(residual["line"], set()).add(cls)
            for site in log.get("machine_raises", []):
                errors.setdefault(site["line"], set()).add(site["exc"])
            for (_, outcome), (src, line, after, handler) in zip(items, sites):
                if outcome is None and after not in reached:
                    problems.append(f"{src}: CPython succeeds; PyLate v0 doesn't reach the "
                                    "next statement")
                elif outcome is not None and line in reached and \
                        outcome not in errors.get(line, set()):
                    problems.append(f"{src}: CPython raises {outcome}; PyLate v0 has "
                                    f"{sorted(errors.get(line, set())) or '{}'} there")
                elif outcome is not None and handler not in reached:
                    problems.append(f"{src}: CPython raises {outcome}; PyLate v0 doesn't reach "
                                    "its handler")
    return problems


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=paths.default_jobs())
    args = parser.parse_args()
    items = statements()
    outcomes = concrete(items)
    # Outcomes that PyLate v0 can't be asked about: a timeout, an exhausted memory limit, or an
    # operand that CPython can't compute.
    pairs = [(item, out) for item, out in zip(items, outcomes)
             if out not in ("TimeoutError", "MemoryError", "BindError")]
    chunks = [(i, pairs[i:i + PER_FILE]) for i in range(0, len(pairs), PER_FILE)]
    problems: list[str] = []
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        for found in pool.map(check_chunk, chunks):
            problems += found
    for problem in problems:
        print(problem)
    print(f"{len(pairs)} statements, {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
