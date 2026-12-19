#!/usr/bin/env python3
"""Check every rule of the abstract interpreter against the CPython runtime.

A rule is *valid* when what CPython actually does on the construct it governs is
contained in what the rule claims. This gate asserts that containment, one rule
at a time, and refuses to pass while any rule has no case at all.

Each case is a whole admitted module. The gate runs it twice -- once under this
interpreter, once under the analyzer -- and compares:

  raised    the class CPython raised must appear among the outcomes the analyzer
            records at the raising line, which the traceback supplies
  bindings  every module-level name CPython left bound must carry a tag that
            covers the value's runtime type
  reached   a module that completes normally must have a normal completion in
            the analyzer, and every statement CPython ran must have a state in
            the analyzer, in a context CPython ran, except in the functions the
            analyzer reports it didn't analyse

The direction is the only one that matters. The analyzer may admit outcomes
CPython did not take on this input; it may not miss one CPython took. Use
`--tight` to see the over-approximation instead.

The rule inventory comes from `pylate --dump-rules`, and the transfer inventory
from the `CLAIM:` markers in `StrataPython/Admission/PyLateV0/Transfers/*.lean`, so neither can drift into
agreement with this file's idea of what exists.

    python3.13 tests/rule_validity.py               # every case, then coverage
    python3.13 tests/rule_validity.py --rule expr:binop
    python3.13 tests/rule_validity.py --coverage     # what has no case yet
    python3.13 tests/rule_validity.py --verbose
"""

from __future__ import annotations

import argparse
import ast
import concurrent.futures
import importlib.util
import inspect
import json
import os
import re
import subprocess
import sys
import tempfile
import traceback
import types

import sys as _sys, os as _os
_sys.path.insert(0, _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))
import paths
paths.on_path()
PYLATE = paths.PYLATE
TRANSFERS = paths.TRANSFERS
CASES = paths.data("rule_validity_cases.json")
#: The older callable-rule corpus. It validates its rules against CPython by the
#: same containment criterion, so it counts for coverage and its rules are not
#: re-authored here; `cpython_conformance.py` is what runs it.
CONFORMANCE = paths.data("callable_rule_scenarios.json")

#: A runtime type, as `type(value).__name__`, and the tag that covers it. A type
#: absent here is reported rather than skipped: it means the case produced a
#: value the domain has no tag for, which is worth seeing.
TYPE_TAG: dict[str, str] = {
    "NoneType": "none",
    "bool": "bool",
    "int": "int",
    "float": "float",
    "complex": "complex",
    "str": "str",
    "bytes": "bytes",
    "list": "list",
    "dict": "dict",
    "set": "set",
    "tuple": "tuple",
    "range": "range",
    "dict_keys": "dict_keys",
    "dict_items": "dict_items",
    "dict_values": "dict_values",
    "generator": "gen",
    "function": "func",
    "type": "type",
    "NotImplementedType": "NotImplemented",
}


# ------------------------------------------------------------------ inventory

def declared_rules() -> list[tuple[str, str]]:
    """`(kind, key)` for every rule in the two rule sets, from the binary."""
    out = subprocess.run(
        [PYLATE, "--dump-rules"], capture_output=True, text=True, check=True
    ).stdout
    rules = []
    for line in out.splitlines():
        if not line.strip():
            continue
        kind, _, key = line.partition("\t")
        rules.append((kind, key))
    return rules


CLAIM = re.compile(r"CLAIM\s+([a-z0-9][a-z0-9-]*):")


def transfer_claims() -> dict[str, str]:
    """`claim id -> file` for every `CLAIM:` marker under `Transfers/`.

    The transfers are hand-written, so they have no rule table to enumerate.
    Each observable step carries a marker in its docstring instead, and this gate
    requires a case per marker -- which is what makes an unclaimed new protocol
    step visible rather than silently untested.
    """
    claims: dict[str, str] = {}
    for name in sorted(os.listdir(TRANSFERS)):
        if not name.endswith(".lean"):
            continue
        path = os.path.join(TRANSFERS, name)
        with open(path, encoding="utf-8") as handle:
            for match in CLAIM.finditer(handle.read()):
                claims[f"transfer:{match.group(1)}"] = name
    return claims


def inventory() -> dict[str, str]:
    """Everything that needs a case: `key -> kind`."""
    items = {key: kind for kind, key in declared_rules()}
    items.update({key: "transfer" for key in transfer_claims()})
    return items


#: The generator that writes `CASES`: the file must be exactly its output, so that running it
#: never drops a case.
GENERATOR = os.path.join(paths.HARNESS, "generators", "rule_validity_gen.py")


def generated_mismatch() -> str | None:
    """Why `CASES` differs from what `GENERATOR` writes, if it does."""
    spec = importlib.util.spec_from_file_location("rule_validity_gen", GENERATOR)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    expected = json.dumps({"cases": module.build()}, indent=1, sort_keys=True) + "\n"
    with open(CASES, encoding="utf-8") as handle:
        actual = handle.read()
    if actual == expected:
        return None
    key = lambda case: json.dumps(case, sort_keys=True)  # noqa: E731
    generated = {key(c) for c in module.build()}
    committed = {key(c) for c in json.loads(actual)["cases"]}
    return (f"{CASES} is not what {GENERATOR} writes: {len(committed - generated)} cases only in "
            f"the file, {len(generated - committed)} only in the generator; add the cases to the "
            "generator and run it")


def load_cases() -> list[dict]:
    with open(CASES, encoding="utf-8") as handle:
        return json.load(handle)["cases"]


def conformance_rules() -> set[str]:
    """Rules the callable-rule corpus already validates against CPython."""
    if not os.path.exists(CONFORMANCE):
        return set()
    with open(CONFORMANCE, encoding="utf-8") as handle:
        return {s["rule_key"] for s in json.load(handle)["scenarios"]}


# -------------------------------------------------------------------- CPython

def run_cpython(source: str) -> dict:
    """Execute a case and record what this interpreter did.

    `lines` is every source line the case actually reached, collected by a trace
    function: a case whose interesting branch never ran is a case that proves
    nothing, and the analyzer's reachability claim is checkable against it.
    """
    executed: set[int] = set()
    filename = "<case>"
    # Per call context, as the analyzer labels them (`ctxLabel`): the exceptions that each line
    # raised, e.g. `(5, "g:12", "TypeError")`.
    raised_in_context: set[tuple[int, str, str]] = set()
    seen_errors: set[int] = set()

    def label(frame) -> str | None:  # noqa: ANN001
        """The analyzer's label of `frame`'s call context, `None` where it has no equivalent: a
        generator runs where it is consumed, and a deep chain is cut by the analyzer."""
        chain: list[str] = []
        while frame is not None and frame.f_code.co_filename == filename:
            if frame.f_code.co_flags & inspect.CO_GENERATOR:
                return None
            caller = frame.f_back
            # A class body runs in its caller's context, as the analyzer runs it.
            if frame.f_code.co_flags & inspect.CO_NEWLOCALS and caller is not None:
                chain.append(f"{frame.f_code.co_qualname}:{caller.f_lineno}")
            frame = caller
        if len(chain) > 20:
            return None
        return " > ".join(reversed(chain)) if chain else "module"

    def tracer(frame, event, arg):  # noqa: ANN001
        if frame.f_code.co_filename == filename:
            if event == "line":
                executed.add(frame.f_lineno)
            elif event == "exception" and id(arg[1]) not in seen_errors:
                # The first frame that sees an exception is where it was raised. The
                # RuntimeError that a generator's StopIteration becomes (PEP 479) is raised by
                # the generator's exit, which the analyzer attributes to no site of the line.
                seen_errors.add(id(arg[1]))
                context = label(frame)
                if context is not None and not isinstance(arg[1].__cause__, StopIteration):
                    raised_in_context.add((frame.f_lineno, context, arg[0].__name__))
            return tracer
        return None

    # The case runs as a real module, as the analyzer assumes: `dataclasses` looks the
    # module up in `sys.modules`, and the case must not inherit this file's
    # `from __future__ import annotations`.
    module = types.ModuleType("case")
    namespace: dict[str, object] = module.__dict__
    code = compile(source, filename, "exec", dont_inherit=True)
    sys.modules["case"] = module
    sys.settrace(tracer)
    try:
        exec(code, namespace)  # noqa: S102 - the case corpus is the input
    except BaseException as error:  # noqa: BLE001 - any outcome is data here
        sys.settrace(None)
        sys.modules.pop("case", None)
        line = None
        for frame, lineno in traceback.walk_tb(error.__traceback__):
            if frame.f_code.co_filename == filename:
                line = lineno
        return {
            "kind": "raise",
            "type": type(error).__name__,
            "line": line,
            "lines": sorted(executed),
            "raised_in_context": sorted(raised_in_context),
        }
    finally:
        sys.settrace(None)
        sys.modules.pop("case", None)
    bindings = {}
    for name, value in namespace.items():
        if name.startswith("__"):
            continue
        kind = type(value).__name__
        if isinstance(value, type):
            kind = "type"
        bindings[name] = kind
    return {"kind": "return", "bindings": bindings, "lines": sorted(executed),
            "raised_in_context": sorted(raised_in_context)}


# ------------------------------------------------------------------- analyzer

def analyze(source: str, directory: str, name: str) -> dict:
    path = os.path.join(directory, f"{name}.py")
    with open(path, "w", encoding="utf-8") as handle:
        handle.write(source)
    # Whichever front end is active -- the Strata AST by default.
    ast_path = paths.make_analyzer_input(path, os.path.join(directory, name))
    log_path = os.path.join(directory, f"{name}.log.json")
    subprocess.run(
        [PYLATE, ast_path, "--src", path, "--policy", "audit", "-o", log_path],
        check=True,
        capture_output=True,
    )
    with open(log_path, encoding="utf-8") as handle:
        return json.load(handle)


def outcomes_at(log: dict, line: int) -> tuple[set[str], bool]:
    """`(classes the analyzer says may escape here, a normal outcome exists)`."""
    raised: set[str] = set()
    normal = False
    for residual in log["residuals"].values():
        if residual["line"] != line:
            continue
        for error in residual["errors"]:
            _, _, outcome = error.partition(" -> ")
            outcome = outcome.strip()
            raised.add(outcome[len("abort "):] if outcome.startswith("abort ")
                       else outcome)
        if residual["cases"] or residual["result"]["tags"]:
            normal = True
    for site in log.get("machine_raises", []):
        if site["line"] == line:
            raised.add(site["exc"])
    return raised, normal


def claimed_tags(log: dict, name: str) -> set[str] | None:
    """The tags the analyzer gives `name` at the end of the module.

    `lines[n].env` is the state *before* line n, so the case sources end in a
    trailing statement the gate appends and the last entry is the final state.
    """
    if not log["lines"]:
        return None
    last = max(log["lines"], key=int)
    entry = log["lines"][last]["env"].get(name)
    if entry is None:
        return None
    tags = set(entry["tags"])
    if entry["funcs"]:
        tags.add("func")
    if entry["classes"]:
        tags.add("type")
    return tags


def static_binding(log: dict, name: str, runtime: str) -> bool:
    """Is this name a static binding rather than a value in the environment?

    A module-level `def` or `class` is resolved by name in this design -- the
    class table answers for a class, devirtualization for a function -- so
    neither appears in `env`. A class is still checked, against the class table.
    A function is not: what the analyzer claims about it is the dispatch target,
    which the site checks and the callable-rule corpus assert instead.
    """
    if runtime == "type":
        return name in log.get("resolution", {}).get("classes", {})
    return runtime == "function"


# -------------------------------------------------------------------- compare

def covers(tags: set[str], runtime: str) -> bool:
    """Does a claimed tag set cover a value of this runtime type?"""
    if "any" in tags:
        return True
    # A type the table does not name is an instance of a user class, which the
    # domain tags by class name. Matching any `obj:` would pass a case that got
    # the class wrong, so this stays exact.
    tag = TYPE_TAG.get(runtime, f"obj:{runtime}")
    return tag in tags


def imported_names(source: str) -> set[str]:
    """Names an `import` binds.

    CPython binds them in the module namespace; the analyzer reads an import for
    its annotation vocabulary and does not give the name a value. Comparing them
    would only measure that difference.
    """
    names: set[str] = set()
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            for alias in node.names:
                names.add(alias.asname or alias.name.split(".")[0])
    return names


def method_name(cls: str, method: ast.FunctionDef) -> str:
    """The analyzer's name for a method: `C.m`, or `C.@get:p` and `C.@set:p` for the accessors
    of a property."""
    for decorator in method.decorator_list:
        if isinstance(decorator, ast.Name) and decorator.id == "property":
            return f"{cls}.@get:{method.name}"
        if isinstance(decorator, ast.Attribute) and decorator.attr == "setter":
            return f"{cls}.@set:{method.name}"
    return f"{cls}.{method.name}"


def is_stub(function: ast.FunctionDef) -> bool:
    """A function whose body is `...`: the analyzer uses its signature and runs no body."""
    return (len(function.body) == 1 and isinstance(function.body[0], ast.Expr)
            and isinstance(function.body[0].value, ast.Constant)
            and function.body[0].value.value is Ellipsis)


def statement_lines(source: str, unanalysed: set[str]) -> set[int]:
    """The first lines of the statements where the analyzer records a state when it reaches
    them: those of module code and of the function bodies it analyses. A def or a class has
    none, and in a class only the methods' bodies count. A function in `unanalysed` (`f`,
    `C.m` or `C.@get:p`) is one the analyzer reports it didn't analyse, which is no claim that
    its body is unreachable; the admission pass decides no rule of such a module."""
    lines: set[int] = set()

    def visit(body: list[ast.stmt]) -> None:
        for statement in body:
            if isinstance(statement, ast.ClassDef):
                for member in statement.body:
                    if (isinstance(member, ast.FunctionDef) and not is_stub(member)
                            and method_name(statement.name, member) not in unanalysed):
                        visit(member.body)
            elif isinstance(statement, ast.FunctionDef):
                if statement.name not in unanalysed and not is_stub(statement):
                    visit(statement.body)
            else:
                lines.add(statement.lineno)
                for field in ("body", "orelse", "finalbody"):
                    visit(getattr(statement, field, []))
                for handler in getattr(statement, "handlers", []):
                    # CPython traces the `except` line when it tests the clause, so that line
                    # counts as run whether or not the clause matched.
                    visit([s for s in handler.body if s.lineno != handler.lineno])

    visit(ast.parse(source).body)
    return lines


def own_lines(source: str) -> dict[int, set[int]]:
    """For each statement, by its first line, the lines that are its own: all of a simple
    statement's, and a compound statement's lines before its first nested statement."""
    spans: dict[int, set[int]] = {}
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.stmt) and not isinstance(node, (ast.FunctionDef, ast.ClassDef)):
            end = node.end_lineno or node.lineno
            for field in ("body", "orelse", "finalbody", "handlers"):
                nested = getattr(node, field, [])
                if nested:
                    end = min(end, max(node.lineno, nested[0].lineno - 1))
            spans.setdefault(node.lineno, set()).update(range(node.lineno, end + 1))
    return spans


def reached_lines(source: str, log: dict, ran: set[int]) -> set[int]:
    """The lines where the analyzer records a state through calls that CPython made, as far as
    the log tells: every call on the state's call chain sits in a statement that CPython ran.
    This leaves out the analysis of a function from its annotations alone, whose chain starts
    at no statement, and calls in statements that CPython never ran. Some limits remain:
    - the states of two calls of one function that CPython both ran are joined;
    - a call that CPython skipped inside a statement it ran still counts, as in
      `f(1) or f("a")`;
    - two statements on one line are not told apart;
    - a function that only an unanalysed function calls has only the states of its analysis
      from its annotations, so its statements are reported, a false alarm that fails visibly."""
    spans = own_lines(source)
    statement_line = {point["node"]: point["line"]
                      for point in log.get("points", {}).values() if point.get("join") is None}

    def call_ran(site: str) -> bool:
        parts = site.split(".")
        for length in range(len(parts), 0, -1):
            line = statement_line.get(".".join(parts[:length]))
            if line is not None:
                return bool(spans.get(line, {line}) & ran)
        return False

    return {point["line"] for point in log.get("points", {}).values()
            if all(call_ran(site) for site in point["frames"])}


def self_test() -> list[str]:
    """Checks the reachability check on a fixed program and a made-up analyzer log. The log
    has a state at line 2 only through the call at line 14, which CPython didn't run, and a
    state at line 12 only under a call at node `9.9`, which no statement holds. So both lines
    count as unreached, and the stub's line 5 is no statement to check."""
    source = ("def f(a: int) -> int:\n    return a\n\n\ndef s(a: int) -> int: ...\n\n\n"
              "x = 1\ntry:\n    y = x\nexcept ValueError:\n    y = 0\nif x == 2:\n"
              "    z = f(1)\n")

    def point(node: str, line: int, frames: list[str]) -> dict:
        return {"node": node, "line": line, "join": None, "frames": frames}

    points = {
        "3": point("3", 8, []), "4": point("4", 9, []), "4.0.0": point("4.0.0", 10, []),
        "5": point("5", 13, []), "5.1.0": point("5.1.0", 14, []),
        "0.1.0 < 5.1.0.1": point("0.1.0", 2, ["5.1.0.1"]),
        "4.1.0 < 9.9": point("4.1.0", 12, ["9.9"]),
    }
    log = {"status": "accepted", "points": points, "module": {"unreached": []}}
    concrete = {"kind": "return", "bindings": {}, "lines": [2, 8, 9, 10, 11, 12, 13]}
    failures = []
    if statement_lines(source, set()) != {2, 8, 9, 10, 12, 13, 14}:
        failures.append(f"statement_lines gives {sorted(statement_lines(source, set()))}")
    expected = ["analyzer calls line(s) [2, 12] unreachable; CPython executed them"]
    if check({}, source, log, concrete) != expected:
        failures.append(f"check gives {check({}, source, log, concrete)}")
    return failures


def check(case: dict, source: str, log: dict, concrete: dict) -> list[str]:
    """Every way this case's CPython outcome escapes the analyzer's claim.

    A case with `"expect": "gap"` pins a known gap: its `gap` lists the problems the
    analyzer has on it today, and the case fails as soon as they change, e.g. once
    the analyzer models the outcome it misses.
    """
    if case.get("expect") == "gap":
        found = check({k: v for k, v in case.items() if k not in ("expect", "gap")},
                      source, log, concrete)
        if found == case["gap"]:
            return []
        return [f"the case pins the known gap {case['gap']}, but the analyzer now has "
                f"{found or 'no problem'}: fix the gap's record and drop the pin"]
    problems: list[str] = []
    rejected = log["status"] != "accepted"
    if case.get("expect") == "rejected":
        if rejected:
            return []
        return ["the case documents a construct outside the subset, but the "
                "checker admitted it"]
    if rejected:
        reasons = [v.get("detail", v) for v in log.get("violations", [])][:2]
        return [f"not admitted by the subset checker: {reasons}"]
    skip = imported_names(source)

    if concrete["kind"] == "raise":
        line = concrete["line"]
        if line is None:
            return [f"CPython raised {concrete['type']} with no line in the case"]
        raised, _ = outcomes_at(log, line)
        module_wide = set(log.get("module", {}).get("may_raise", []))
        if concrete["type"] not in raised | module_wide:
            problems.append(
                f"CPython raises {concrete['type']} at line {line}; analyzer "
                f"has {sorted(raised) or '{}'} there, "
                f"module-wide {sorted(module_wide) or '{}'}"
            )
    else:
        for name, runtime in sorted(concrete["bindings"].items()):
            if name in skip:
                continue
            tags = claimed_tags(log, name)
            if tags is None:
                if static_binding(log, name, runtime):
                    continue
                problems.append(
                    f"CPython leaves `{name}` bound to a {runtime}; the "
                    "analyzer's final environment has no entry for it"
                )
                continue
            if not covers(tags, runtime):
                problems.append(
                    f"`{name}` is a {runtime} at runtime; analyzer claims "
                    f"{sorted(tags)}"
                )

    problems += context_problems(log, concrete)
    ran = set(concrete["lines"])
    unanalysed = set(log.get("module", {}).get("unreached", []))
    unreached = statement_lines(source, unanalysed) - reached_lines(source, log, ran)
    both = sorted(unreached & ran)
    if both:
        problems.append(
            f"analyzer calls line(s) {both} unreachable; CPython executed them"
        )
    return problems


def context_problems(log: dict, concrete: dict) -> list[str]:
    """The exceptions that a site raised in one call context and that the analyzer's slice for
    that context lacks. A miss in one context can hide behind the other contexts in the merged
    check above, e.g. the TypeError of `"%d" % t` for one argument and not for another. A site
    without a slice for the context is left to the merged checks: some sites have rows only for
    some values, e.g. the iteration of a dict and not of a list."""
    sites: dict[int, list[dict]] = {}
    for residual in log.get("residuals", {}).values():
        if residual.get("contexts"):
            sites.setdefault(residual["line"], []).append(residual)
    module_wide = set(log.get("module", {}).get("may_raise", []))
    problems = []
    for line, context, cls in concrete.get("raised_in_context", []):
        here = [r["contexts"][context] for r in sites.get(line, []) if context in r["contexts"]]
        if not here:
            continue
        errors = {e.partition(" -> ")[2].strip().removeprefix("abort ")
                  for slice_ in here for e in slice_["errors"]}
        # A raise that a transfer makes without a row has no context; it counts in each.
        errors |= {site["exc"] for site in log.get("machine_raises", []) if site["line"] == line}
        if cls not in errors | module_wide:
            problems.append(f"CPython raises {cls} at line {line} in context {context}; the "
                            f"analyzer has {sorted(errors) or '{}'} there in that context")
    return problems


def loose(case: dict, log: dict, concrete: dict) -> list[str]:
    """Outcomes the analyzer admits that this input cannot take. Not soundness."""
    if log["status"] != "accepted" or concrete["kind"] != "return":
        return []
    notes = []
    for name, runtime in sorted(concrete["bindings"].items()):
        tags = claimed_tags(log, name) or set()
        tag = TYPE_TAG.get(runtime, f"obj:{runtime}")
        extra = sorted(tags - {tag})
        if extra:
            notes.append(f"`{name}` is a {runtime}; also admits {extra}")
    return notes


# ----------------------------------------------------------------------- main

def source_of(case: dict) -> str:
    """The case body plus the trailing statement that exposes the final state."""
    body = case["source"]
    if not body.endswith("\n"):
        body += "\n"
    return body + "pass\n"


def too_old(case: dict) -> str | None:
    """Why this interpreter cannot run the case, if it cannot.

    A case may need a newer `typing` than the host provides -- `ReadOnly` is
    3.13 -- and executing it there raises `ImportError` before reaching the rule.
    That is reported as a skip rather than an unsound result, and counted, so the
    coverage figure cannot claim a rule is exercised here when it is not.
    """
    need = case.get("min_python")
    if need and tuple(sys.version_info[:len(need)]) < tuple(need):
        want = ".".join(str(n) for n in need)
        have = ".".join(str(n) for n in sys.version_info[:2])
        return f"needs Python {want}, running {have}"
    return None


def run_case(case: dict) -> dict:
    if (reason := too_old(case)) is not None:
        return {"case": case, "problems": [], "notes": [], "concrete": {},
                "skipped": reason}
    source = source_of(case)
    ident = f"{case['rule'].replace(':', '_').replace('.', '_')}_{case['name']}"
    try:
        concrete = run_cpython(source)
        with tempfile.TemporaryDirectory() as directory:
            log = analyze(source, directory, ident)
    except Exception as error:  # noqa: BLE001
        return {"case": case, "problems": [f"harness error: {error!r}"],
                "notes": [], "concrete": {}}
    return {
        "case": case,
        "problems": check(case, source, log, concrete),
        "notes": loose(case, log, concrete),
        "concrete": concrete,
    }


def report_coverage(items: dict[str, str], cases: list[dict]) -> int:
    here = {case["rule"] for case in cases}
    elsewhere = conformance_rules()
    covered = here | elsewhere
    stray = sorted(covered - set(items))
    missing_by_kind: dict[str, list[str]] = {}
    for key, kind in items.items():
        if key not in covered:
            missing_by_kind.setdefault(kind, []).append(key)
    total_missing = sum(len(v) for v in missing_by_kind.values())
    for kind in sorted(set(items.values())):
        keys = [k for k, v in items.items() if v == kind]
        mine = sum(1 for k in keys if k in here)
        theirs = sum(1 for k in keys if k in elsewhere and k not in here)
        print(f"  {kind:9s} {mine + theirs:3d}/{len(keys):3d} rules with a case"
              f"  ({mine} here, {theirs} in the callable-rule corpus)")
    for kind, keys in sorted(missing_by_kind.items()):
        print(f"\n  {kind} rules with no case ({len(keys)}):")
        for key in sorted(keys):
            print(f"    {key}")
    if stray:
        print(f"\n  cases naming no declared rule ({len(stray)}):")
        for key in stray:
            print(f"    {key}")
    return total_missing + len(stray)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--rule", action="append", dest="rules")
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--tight", action="store_true",
                        help="report over-approximation instead of unsoundness")
    parser.add_argument("--coverage", action="store_true",
                        help="only report which rules have no case")
    parser.add_argument("--jobs", type=int, default=paths.default_jobs())
    args = parser.parse_args()

    broken = self_test()
    if broken:
        print("the gate's own reachability check is broken:", *broken, sep="\n  ")
        return 1
    stale = generated_mismatch()
    if stale:
        print(stale)
        return 1
    items = inventory()
    cases = load_cases()
    if args.coverage:
        print(f"{len(cases)} cases over {len(items)} rules")
        return 1 if report_coverage(items, cases) else 0

    selected = cases
    if args.rules:
        selected = [c for c in cases if c["rule"] in set(args.rules)]
        if not selected:
            print(f"no case for {args.rules}", file=sys.stderr)
            return 2

    failures, notes, skipped = [], [], []
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        for result in pool.map(run_case, selected):
            case = result["case"]
            label = f"{case['rule']} / {case['name']}"
            if result.get("skipped"):
                skipped.append((label, result["skipped"], case["rule"]))
                print(f"skip    {label} ({result['skipped']})")
            elif result["problems"]:
                failures.append((label, result["problems"]))
                print(f"UNSOUND {label}")
                for problem in result["problems"]:
                    print(f"        {problem}")
            elif args.verbose:
                kind = result["concrete"].get("kind", "?")
                print(f"ok      {label} ({kind})")
            if result["notes"]:
                notes.append((label, result["notes"]))

    print(f"\n{len(selected)} cases, {len(failures)} unsound"
          + (f", {len(skipped)} skipped on this interpreter" if skipped else ""))
    if args.tight:
        print(f"{len(notes)} cases over-approximate:")
        for label, entries in notes:
            for note in entries:
                print(f"  {label}: {note}")

    if not args.rules:
        print("\ncoverage:")
        # A rule whose only case was skipped has a case but was not exercised
        # here; say so rather than counting it as covered without qualification.
        unexercised = sorted({rule for _, _, rule in skipped}
                             - {c["rule"] for c in selected
                                if not c.get("min_python")})
        if unexercised:
            print(f"  not exercised on this interpreter: "
                  f"{', '.join(unexercised)}")
        uncovered = report_coverage(items, cases)
        if uncovered:
            print(f"\n{uncovered} rules have no validity case")
            return 1
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
