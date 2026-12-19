#!/usr/bin/env python3
"""Check that the analyzer records an obligation wherever CPython runs a method of a value of
unknown type.

A value of unknown type, e.g. a parameter `x: Any`, may be an object whose `__eq__`, `__hash__`,
`__iter__` or `__index__` runs any code, e.g. code that changes the dict a loop iterates. The
analyzer doesn't follow such code, so each operation that may run it must record an obligation
of a kind under which the admission pass leaves its rules unchecked, e.g. `dispatch-any`.

The oracle puts the unknown value `x` in each position of each operation: as an operand, an
argument, an index or an iterable, inside a list, a tuple, a dict, a set or a frozen dataclass
instance, and as a stored key of a dict or a set that the operation looks a key up in. CPython
runs the operation in `f` on an object whose every special method notes that it ran. The
analyzer runs `f` from its annotations alone, so `x` is of unknown type. Each case where one of
the object's methods ran must have such an obligation at the operation's line. A case that the
subset checker rejects is sound, and is listed as refused; so is a case whose line the analyzer
doesn't reach, which the admission pass's check of states covers.

    python3 harness/gates/unknown_oracle.py
    python3 harness/gates/unknown_oracle.py --verbose
"""

from __future__ import annotations

import argparse
import concurrent.futures
import contextlib
import io
import os
import sys
import tempfile
import types
import warnings

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import paths  # noqa: E402

paths.on_path()
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rule_validity  # noqa: E402

#: The obligation kinds under which the admission pass leaves its rules unchecked
#: (`skippingKinds` in StrataPython/Admission.lean).
SKIPPING = {"dispatch-any", "deferred-dispatch", "special-method", "skipped-user-code",
            "external-havoc"}

#: What the analyzer reads: `f`, whose operation stands at `LINE`.
HEADER = """from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class P:
    v: Any


class B:
    def __init__(self, v: Any) -> None:
        self.v = v

    def get(self) -> Any:
        return self.v


def g(v: Any) -> Any:
    return v


def f(x: Any) -> None:
"""
LINE = 23

#: What only CPython runs: an object whose every special method notes the function that ran it.
TAIL = '''


CALLED = []


class X:
'''

#: Each special method of `X`, with the value it returns after noting the call.
METHODS = {
    "__eq__": "NotImplemented", "__ne__": "NotImplemented", "__lt__": "NotImplemented",
    "__le__": "NotImplemented", "__gt__": "NotImplemented", "__ge__": "NotImplemented",
    "__hash__": "0", "__index__": "0", "__int__": "0", "__float__": "0.0", "__len__": "0",
    "__bool__": "False", "__iter__": "iter(())", "__contains__": "False",
    "__length_hint__": "0", "__str__": "'x'", "__repr__": "'x'", "__format__": "'x'",
    "__round__": "0", "__abs__": "0", "__neg__": "0", "__call__": "0", "__getitem__": "0",
    "__matmul__": "NotImplemented", "__rmatmul__": "NotImplemented", "__getattr__": "0",
}
for _name in ["add", "sub", "mul", "mod", "and", "or", "xor", "floordiv", "truediv", "pow"]:
    METHODS[f"__{_name}__"] = "NotImplemented"
    METHODS[f"__r{_name}__"] = "NotImplemented"

#: The positions of the unknown value: alone, inside a container, as a dataclass field, and read
#: back out of a container, a field, a method or a function.
VALUES = ["x", "[x]", "(x,)", "(1, x)", "{x}", "{x: 1}", "{1: x}", "P(x)", "[P(x)]", "(P(x),)",
          "(x, 1)[0]", "[x][0]", "{1: x}[1]", "P(x).v", "[P(x)][0].v", "x if True else 1",
          "g(x)", "B(x).v", "B(x).get()"]

#: The operations, each with `{y}` for one of `VALUES`.
OPERATIONS = [
    "r = {y} == {y}", "r = {y} != 1", "r = {y} < {y}", "r = 1 < {y} < 2", "r = 1 in {y}",
    "r = {y} in [1]", "r = {y} in (1,)", "r = {y} in {{1}}", "r = {y} in {{1: 1}}",
    "r = {y} in 'a'", "r = {y} in range(3)", "r = hash({y})", "r = {{{y}}}", "r = {{{y}: 1}}",
    "r = [1, 2][{y}]", "r = (1, 2)[{y}]", "r = 'ab'[{y}]", "r = range(3)[{y}]",
    "r = {{1: 1}}[{y}]", "r = {{1: 1}}.get({y})", "r = {{1: 1}}.pop({y}, 0)",
    "r = {{1: 1}}.setdefault({y}, 1)", "r = {{1}}.add({y})", "r = {{1}}.discard({y})",
    "r = [1].count({y})", "r = (1,).count({y})", "r = range(3).count({y})",
    "r = [1].index({y})", "r = (1,).index({y})", "r = range(3).index({y})",
    "r = [1].remove({y})", "r = len({y})", "r = bool({y})", "r = not {y}",
    "r = 1 if {y} else 2", "r = list({y})", "r = tuple({y})", "r = set({y})",
    "r = sorted({y})", "r = ''.join({y})", "r = [1] + {y}", "r = {y} + [1]", "r = {y} * 2",
    "r = 2 * {y}", "r = {y} + 1", "r = 1 + {y}", "r = f'{{{y}}}'", "r = str({y})",
    "r = repr({y})", "r = '%s' % ({y},)", "r = isinstance({y}, int)", "r = {{1}} & {y}",
    "r = {y} & {{1}}", "r = {{1}} | {y}", "r = {{1: 1}} | {y}", "r = max({y})",
    "r = min([{y}, 1])", "r = sum([{y}])", "r = abs({y})", "r = int({y})",
    "r = [v for v in {y}]", "r = {{v: 1 for v in {y}}}", "r = dict.fromkeys({y})",
    "r = [1].extend({y})", "r = {{1: 1}}.update({y})", "r = {y}[0]", "r = iter({y})",
    "r = print({y})", "r = divmod({y}, 1)", "r = round({y})", "for v in {y}: pass",
    "a, b = {y}", "d = {{{y}: 1}}; r = d.get(1)", "d = {{{y}: 1}}; r = d[1]",
    "d = {{{y}: 1}}; d[1] = 2", "s = {{{y}}}; s.add(1)", "s = {{{y}}}; r = 1 in s",
    "s = {{{y}}}; r = s & {{1}}", "xs = [1]; xs[{y}] = 2",
    "r = 'ab'.count('a', {y})", "r = 'ab'.find('a', 0, {y})", "r = 'ab'.startswith('a', {y})",
    "r = [1, 2].index(2, {y})", "r = (1, 2).index(2, {y})", "r = [1].insert({y}, 1)",
    "r = [1, 2].pop({y})", "r = 'a' * {y}", "r = [0] * {y}", "r = range({y})",
    "r = 'ab'.center({y})", "r = '%d' % {y}", "r = {y} in {{1: 1}}.keys()",
    "r = (1, {y}) == (1, 2)", "r = [{y}] == [1]", "r = {{{y}: 1}} == {{1: 1}}", "r = {y} is None",
    "r = {y} ** 2", "r = -{y}", "r = {y} // 1", "r = {y} % 2", "r = {y} @ 1", "r = {y}.attr",
    "r = {y}()", "r = {y}[1:]", "r = str(({y},))", "r = '{{}}'.format({y})", "r = [1, 2][{y}:]",
]


def x_class() -> str:
    """The class `X`, each of whose special methods notes that it ran."""
    lines = [TAIL]
    for name, value in METHODS.items():
        lines.append(f"    def {name}(self, *args):\n"
                     f"        CALLED.append(__import__('sys')._getframe(1).f_code.co_name)\n"
                     f"        return {value}\n")
    return "\n".join(lines)


def cases() -> list[dict]:
    """Every generated case, named after its operation."""
    out = []
    for operation in OPERATIONS:
        for y in VALUES:
            text = operation.format(y=y)
            out.append({"name": text, "analyzed": HEADER + "    " + text + "\n"})
    return out


def ran_unknown_code(case: dict) -> bool:
    """Whether CPython runs a method of `X` while `f` runs the operation."""
    source = case["analyzed"] + x_class() + "\ntry:\n    f(X())\nexcept Exception:\n    pass\n"
    module = types.ModuleType("case")
    namespace = module.__dict__
    sys.modules["case"] = module
    try:
        with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
            # A case such as `[1, 2][[x]]` warns at compile time.
            warnings.simplefilter("ignore")
            exec(compile(source, "<case>", "exec", dont_inherit=True), namespace)  # noqa: S102
    except BaseException:  # noqa: BLE001 - any outcome is data here
        pass
    finally:
        sys.modules.pop("case", None)
    return bool(namespace.get("CALLED"))


def run(case: dict) -> dict:
    """The case's CPython outcome and, if it runs unknown code, the analyzer's verdict."""
    if not ran_unknown_code(case):
        return {"case": case, "kept": False}
    with tempfile.TemporaryDirectory() as directory:
        log = rule_validity.analyze(case["analyzed"], directory, "case")
    if log["status"] != "accepted":
        return {"case": case, "kept": True, "refused": True}
    reached = any(point.get("line") == LINE for point in log.get("points", {}).values())
    if not reached:
        return {"case": case, "kept": True, "refused": False, "unreached": True}
    covered = any(o["line"] == LINE and o["kind"] in SKIPPING for o in log["obligations"])
    return {"case": case, "kept": True, "refused": False, "unreached": False,
            "unsound": not covered}


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--jobs", type=int, default=paths.default_jobs())
    args = parser.parse_args()
    generated = cases()
    kept, refused, unreached, unsound = 0, [], [], []
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        for result in pool.map(run, generated):
            if not result["kept"]:
                continue
            kept += 1
            name = result["case"]["name"]
            if result["refused"]:
                refused.append(name)
            elif result["unreached"]:
                unreached.append(name)
            elif result["unsound"]:
                unsound.append(name)
                print(f"UNSOUND {name}: no obligation at the line where CPython runs code of x")
            elif args.verbose:
                print(f"ok      {name}")
    if args.verbose:
        for name in refused:
            print(f"refused {name}")
        for name in unreached:
            print(f"unreached {name}")
    print(f"{len(generated)} cases, {kept} run code of the unknown value in CPython, "
          f"{len(refused)} refused by the subset checker, {len(unreached)} on a line that the "
          f"analyzer doesn't reach, {len(unsound)} unsound")
    return 1 if unsound else 0


if __name__ == "__main__":
    sys.exit(main())
