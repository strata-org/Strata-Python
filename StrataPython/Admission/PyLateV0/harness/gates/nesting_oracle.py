#!/usr/bin/env python3
"""Check that the analyzer models every RecursionError that a deep or self-referencing value
causes in a builtin operation.

CPython compares, hashes and formats the elements of a container recursively in C, e.g.
`a.count(b)` compares `b` with each element of `a`, and comparing two lists built by `x = [x]`
in a loop recurses until CPython raises RecursionError. No Python frame is involved, so the
analyzer's bound on the call depth doesn't cover it: each rule that compares, hashes or formats
elements must add the RecursionError itself.

The oracle builds deep lists, self-referencing lists, deep tuples and chains of frozen dataclass
instances, and applies each operation
to them: every method and function in `pylate --dump-signatures` whose receiver is a list, a
tuple, a dict or a set, or that is a builtin function, with each argument one of those values;
and the comparison and set operators, `in`, subscripts, literals and formatting. It keeps each case
where CPython raises RecursionError, and checks it as `rule_validity.py` checks a case: the
analyzer must record a RecursionError at the line. A case that the subset checker rejects is
sound, and is listed as refused.

    python3 harness/gates/nesting_oracle.py
    python3 harness/gates/nesting_oracle.py --verbose
"""

from __future__ import annotations

import argparse
import concurrent.futures
import contextlib
import io
import os
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import paths  # noqa: E402

paths.on_path()
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rule_validity  # noqa: E402

#: The values: two deep lists, two self-referencing lists, two deep tuples, two chains of frozen
#: dataclass instances, whose generated `__hash__` hashes their fields, and a chain of instances
#: of a subclass, which inherits that `__hash__`.
SETUP = """from dataclasses import dataclass


@dataclass(frozen=True)
class N:
    nxt: object


class M(N):
    pass


a = [0]
b = [0]
ta = (0,)
tb = (0,)
for i in range(100000):
    a = [a]
    b = [b]
    ta = (ta,)
    tb = (tb,)
ca = []
ca.append(ca)
cb = []
cb.append(cb)
na = N(None)
nb = N(None)
for i in range(3000):
    na = N(na)
    nb = N(nb)
mb = M(None)
for i in range(3000):
    mb = M(mb)
"""

#: The receivers of each type, built from the values or shallow, and the arguments to pass.
RECEIVERS = {
    "list": ["[a]", "[ca]", "[ta]", "[1]"],
    "tuple": ["(a,)", "(ca,)", "(ta,)", "(1,)"],
    "dict": ["{ta: a}", "{}", "{1: 1}"],
    "set": ["{ta}", "set()", "{1}"],
}
ARGUMENTS = ["b", "cb", "tb", "[tb]", "{tb: b}", "nb", "[nb]", "mb"]

#: The operations that aren't calls, each with `{x}` and `{y}` for its operands.
OPERATIONS = [
    "r = {x} == {y}", "r = {x} != {y}", "r = {x} < {y}", "r = {x} <= {y}", "r = {x} > {y}",
    "r = {x} >= {y}", "r = {y} in {x}", "r = {y} not in {x}", "r = {{1: {x}}} == {{1: {y}}}",
    "r = ({x},) == ({y},)", "r = [v for v in [{x}] if v == {y}]",
    "r = {x} | {y}", "r = {x} & {y}", "r = {x} - {y}", "r = {x} ^ {y}",
]
OPERAND_PAIRS = [("a", "b"), ("ca", "cb"), ("ta", "tb"), ("[a]", "b"), ("(ta,)", "tb"),
                 ("{ta}", "tb"), ("{ta: 1}", "tb"), ("{ta}", "{tb}"), ("{ta: 1}", "{tb: 2}"),
                 ("{ta: 1}.keys()", "{tb: 1}.keys()"), ("{1: ta}.items()", "{1: tb}.items()"),
                 ("set()", "nb"), ("{}", "nb"), ("{1}", "{nb}")]
KEY_OPERATIONS = [
    "d = {ta: 1}\nr = d[tb]", "d = {ta: 1}\nd[tb] = 2", "d = {ta: 1}\ndel d[tb]",
    "r = {ta, tb}", "r = {ta: 1, tb: 2}", "r = f'{a}'", "r = '%s' % (a,)", "print(a)",
    "r = {nb}", "r = {nb: 1}", "r = {mb}", "r = mb in set()",
    "try:\n    raise ValueError(a)\nexcept ValueError as e:\n    r = str(e)",
    "try:\n    raise ValueError(a)\nexcept ValueError as e:\n    r = repr(e)",
    "try:\n    raise ValueError(a)\nexcept ValueError as e:\n    print(e)",
    "try:\n    raise ValueError(a)\nexcept ValueError as e:\n    r = f'{e}'",
    "try:\n    raise ValueError(a)\nexcept ValueError as e:\n    r = '%s' % (e,)",
    "try:\n    raise ValueError(a)\nexcept ValueError as e:\n    r = '{}'.format(e)",
    "try:\n    raise ValueError(a)\nexcept ValueError as e:\n    r = str([e])",
    "e = ValueError(a)\nr = str(e)",
    "try:\n    r = {1: 1}[tb]\nexcept KeyError as e:\n    r = str(e)",
    "try:\n    r = {1: 1}.pop(tb)\nexcept KeyError as e:\n    print(e)",
    "try:\n    {1}.remove(tb)\nexcept KeyError as e:\n    r = repr(e)",
    "try:\n    del {1: 1}[tb]\nexcept KeyError as e:\n    r = f'{e}'", "d = {}\nd[nb] = 1", "d = {}\nr = d.get(nb)",
]


def signatures() -> list[tuple[str, str, int, bool]]:
    """Each modelled callable as (receiver type or "", name, required positionals, variadic)."""
    out = subprocess.run([paths.PYLATE, "--dump-signatures"], check=True,
                         capture_output=True, text=True).stdout
    rows = []
    for line in out.splitlines():
        fields = line.split("\t")
        if len(fields) < 3:
            continue
        name, params, variadic = fields[0], fields[1], fields[2] == "true"
        required = sum(1 for p in params.split(",") if p and p.split(":")[1] != "keywordOnly"
                       and p.split(":")[2] == "required")
        if "." in name:
            receiver, method = name.split(".", 1)
            if receiver in RECEIVERS:
                rows.append((receiver, method, required, variadic))
        else:
            rows.append(("", name, required, variadic))
    return rows


def cases() -> list[dict]:
    """Every generated case, named after its operation."""
    out = []

    def add(name: str, operation: str) -> None:
        out.append({"name": name, "rule": "nesting", "source": SETUP + operation + "\n"})

    for receiver, method, required, variadic in signatures():
        count = max(required, 1 if variadic else 0)
        for argument in ARGUMENTS:
            call = ", ".join([argument] * count)
            if receiver:
                for built in RECEIVERS[receiver]:
                    add(f"{receiver}.{method}({call}) on {built}",
                        f"x = {built}\nr = x.{method}({call})")
            elif count:
                add(f"{method}({call})", f"r = {method}({call})")
    for operation in OPERATIONS:
        for x, y in OPERAND_PAIRS:
            add(operation.format(x=x, y=y), operation.format(x=x, y=y))
    for operation in KEY_OPERATIONS:
        add(operation.replace("\n", "; "), operation)
    return out


def run(case: dict) -> dict:
    """The case's CPython outcome and, if it raises RecursionError, the analyzer's verdict."""
    source = rule_validity.source_of(case)
    # A case may print, e.g. `print(cb)` prints `[[...]]`.
    with contextlib.redirect_stdout(io.StringIO()):
        concrete = rule_validity.run_cpython(source)
    if concrete.get("kind") != "raise" or concrete.get("type") != "RecursionError":
        return {"case": case, "kept": False}
    result = rule_validity.run_case(case)
    refused = any("not admitted by the subset checker" in p for p in result["problems"])
    return {"case": case, "kept": True, "refused": refused,
            "problems": [] if refused else result["problems"]}


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--jobs", type=int, default=paths.default_jobs())
    args = parser.parse_args()
    generated = cases()
    kept, refused, unsound = 0, [], []
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        for result in pool.map(run, generated):
            if not result["kept"]:
                continue
            kept += 1
            name = result["case"]["name"]
            if result["refused"]:
                refused.append(name)
            elif result["problems"]:
                unsound.append(name)
                print(f"UNSOUND {name}")
                for problem in result["problems"]:
                    print(f"        {problem}")
            elif args.verbose:
                print(f"ok      {name}")
    if args.verbose:
        for name in refused:
            print(f"refused {name}")
    print(f"{len(generated)} cases, {kept} raise RecursionError in CPython, "
          f"{len(refused)} refused by the subset checker, {len(unsound)} unsound")
    return 1 if unsound else 0


if __name__ == "__main__":
    sys.exit(main())
