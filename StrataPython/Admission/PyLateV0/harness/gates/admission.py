#!/usr/bin/env python3
"""Assert the admission outcome of every corpus program against a stated manifest.

    python3 harness/gates/admission.py
    python3 harness/gates/admission.py --verbose
    python3 harness/gates/admission.py --bless      # restate the manifest

`harness/data/admission_expected.json` says, per program, whether the subset
checker must accept or reject it, and for a rejection exactly which violation
rules it must report. That is the accept/reject half of the expectation story,
stated rather than implied by a digest: `expected.json` pins a rejection as a
hash of its rule multiset, so reading it tells you nothing about *why* a program
is rejected, and a rule set that changes into another of the same size is a
digest change with no explanation attached.

It runs the checker itself rather than reading the logs `run_all.py` leaves
behind: those would pass against a stale file, which is the failure mode a gate
exists to prevent.

Admission is decided by the lowering, before any policy applies and without the
fixpoint, so this uses `pylate --check-only` and each program is checked once. The gate
also pins the reader's speed on generated programs, and the analysis's budget, which needs
the full analysis.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import re
import os
import resource
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import paths  # noqa: E402

MANIFEST = paths.data("admission_expected.json")


def corpus_programs() -> list[str]:
    """Every corpus program, keyed the way the manifest keys them."""
    found = []
    for root, _dirs, files in os.walk(paths.CORPUS):
        for name in sorted(files):
            if not name.endswith(".py") or name.startswith("gen_"):
                continue
            if name.endswith((".annotated.py", ".checked.py")):
                continue
            if "__pycache__" in root:
                continue
            found.append(os.path.relpath(os.path.join(root, name), paths.CORPUS))
    return sorted(found)


def admission_of(key: str) -> dict:
    """Run the checker on one program and report what it decided."""
    source = os.path.join(paths.CORPUS, key)
    with tempfile.TemporaryDirectory() as directory:
        stem = key.replace(os.sep, "_")
        # Whichever front end is active -- the Strata AST by default.
        ast_path = paths.make_analyzer_input(source, os.path.join(directory, stem))
        log_path = os.path.join(directory, f"{stem}.log.json")
        # `--check-only` stops after lowering and admission. The verdict does not
        # depend on the policy or the fixpoint, and skipping the analysis is what
        # takes this gate from ~105s to a couple of seconds -- almost all of that
        # was analysing one 4,000-line program it never needed to analyse.
        subprocess.run([paths.PYLATE, ast_path, "--src", source,
                        "--check-only", "-o", log_path],
                       check=True, capture_output=True)
        with open(log_path, encoding="utf-8") as handle:
            log = json.load(handle)
    if log["status"] == "rejected":
        return {"key": key, "admission": "rejected",
                "violations": sorted({v["rule"] for v in log["violations"]})}
    return {"key": key, "admission": "accepted"}


#: The generated programs that pin the reader's speed, with the CPU seconds each may take. Each
#: takes well under a second. A recursion check that is cubic in the number of functions takes
#: 38 s and more than 10 minutes on them.
SPEED_PROGRAMS = {
    # 2000 functions, each with a method call.
    "method_calls": ("xs = [0]\n" + "".join(
        f"def f{i}(ys: list) -> int:\n    ys.append({i})\n    return {i}\n\n"
        for i in range(2000)), 10.0),
    # A chain of 2000 functions, each calling the one before.
    "call_chain": ("def f0() -> int:\n    return 0\n\n" + "".join(
        f"def f{i}() -> int:\n    return f{i - 1}()\n\n" for i in range(1, 2000)), 10.0),
}


#: Each timed program's name, CPU seconds and bound, in the order they ran, for the summary line.
TIMED: list[tuple[str, float, float]] = []

#: How many times its bound a timed program may take on the clock before it is stopped as hung.
HANG_FACTOR = 10


def child_cpu_seconds() -> float:
    """The CPU time, user and system, of this process's children that have ended. The timed
    programs run beside the other tests of a build, so their bounds are on the analyzer's own CPU
    time, which that load changes much less than the time on the clock; the clock only stops a run
    that hangs."""
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def speed_failures() -> list[str]:
    """The generated programs that the reader admits too slowly, or doesn't admit."""
    failures = []
    for name, (source, bound) in SPEED_PROGRAMS.items():
        with tempfile.TemporaryDirectory() as directory:
            path = os.path.join(directory, f"{name}.py")
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(source)
            ast_path = paths.make_analyzer_input(path, os.path.join(directory, name))
            log_path = os.path.join(directory, "log.json")
            start = child_cpu_seconds()
            try:
                subprocess.run([paths.PYLATE, ast_path, "--src", path, "--check-only",
                                "-o", log_path], check=True, capture_output=True,
                               timeout=HANG_FACTOR * bound)
            except subprocess.TimeoutExpired:
                failures.append(f"speed program {name}: stopped after {HANG_FACTOR * bound} s "
                                "on the clock")
                continue
            seconds = child_cpu_seconds() - start
            TIMED.append((name, seconds, bound))
            with open(log_path, encoding="utf-8") as handle:
                status = json.load(handle)["status"]
        if status != "accepted":
            failures.append(f"speed program {name}: {status}, expected accepted")
        if seconds > bound:
            failures.append(f"speed program {name}: {seconds:.1f} s of CPU time, more than "
                            f"{bound} s")
    return failures


def doubled_comp() -> str:
    """`StrataPython/Admission/PyLateV0/corpus/generated/comp.py` with its functions and their calls twice: the second copy
    renames each `U<n>` to `U<n>r1`. About twice the module, for the budget's bound on work."""
    with open(os.path.join(paths.LIB, "corpus", "generated", "comp.py"),
              encoding="utf-8") as handle:
        source = handle.read()
    start = source.index("\ndef U000")
    head, units = source[:start + 1], source[start + 1:]
    renamed = re.sub(r"\bU(\d{3})_", r"U\1r1_", units)
    return head + units + "\n\n" + renamed


def literal_keys(n: int, stores: int = 20) -> str:
    """A dict with `n` literal keys, a name that may hold any of them, and `stores` stores
    through it."""
    keys = [f"s{i}" for i in range(n)]
    lines = [f"xs = {keys!r}", "d = {" + ", ".join(f"{k!r}: {i}" for i, k in enumerate(keys)) + "}",
             "x = xs[0]", "for s in xs:", "    x = s"]
    lines += [f"d[x] = {i}" for i in range(stores)]
    return "\n".join(lines) + "\n"


#: Generated programs that pin PyLate's budget: their source, the extra arguments, the status
#: and steps the run must report (None: any), and the CPU seconds it may take. A step costs one, and
#: one more per 64 cells and names of the state it runs on (`stepCost`).
BUDGET_PROGRAMS = {
    # A loop, analysed in full.
    "loop": ("def f(c: bool) -> int:\n    x = 0\n    while c:\n        x = x + 1\n    return x\n\n\n"
             "r = f(True)\n", [], "accepted", 34, 10.0),
    # The same loop, cut at the call, at the first statement, and in the loop.
    "call_cut": ("def f(c: bool) -> int:\n    x = 0\n    while c:\n        x = x + 1\n    return x\n\n\n"
                 "r = f(True)\n", ["--budget", "1"], "budget_spent", 1, 10.0),
    "statement_cut": ("def f(c: bool) -> int:\n    x = 0\n    while c:\n        x = x + 1\n    return x\n\n\n"
                      "r = f(True)\n", ["--budget", "2"], "budget_spent", 2, 10.0),
    "loop_cut": ("def f(c: bool) -> int:\n    x = 0\n    while c:\n        x = x + 1\n    return x\n\n\n"
                 "r = f(True)\n", ["--budget", "6"], "budget_spent", 6, 10.0),
    # Constructors that each run two of the level below: 2^17 calls of __init__. This and the
    # programs below time the analysis without the log (`--status-only`).
    "constructors": ("class C0:\n    def __init__(self) -> None:\n        pass\n\n\n" + "".join(
        f"class C{i}:\n    def __init__(self) -> None:\n        C{i - 1}()\n        C{i - 1}()\n\n\n"
        for i in range(1, 18)) + "c = C17()\n", ["--status-only"], "accepted", 917501, 30.0),
    # A root function whose parameter is a class with two and three fields of its own type: a
    # tree of objects of 12 levels, built from the annotation, which spends the materialization
    # cap.
    "recursive_two": ('from dataclasses import dataclass\n\n\n@dataclass(frozen=True)\n'
                      'class Node:\n    f0: "Node"\n    f1: "Node"\n\n\n'
                      'def touch(n: Node) -> int:\n    return 0\n', [], "budget_spent", 1, 30.0),
    "recursive_three": ('from dataclasses import dataclass\n\n\n@dataclass(frozen=True)\n'
                        'class Node:\n    f0: "Node"\n    f1: "Node"\n    f2: "Node"\n\n\n'
                        'def touch(n: Node) -> int:\n    return 0\n', [], "budget_spent", 1, 30.0),
    # 400 root functions with three annotated parameters each: the cap is per function.
    "many_roots": ("".join(f"def f{i}(a: int, b: str, c: bool) -> int:\n    return a\n\n\n"
                           for i in range(400)), [], "accepted", 1200, 30.0),
    # Literals of 8000 elements: each element is a step, and the run takes time linear in it.
    "dict_literal": ("d = {" + ", ".join(f'"k{i}": {i}' for i in range(8000)) + "}\n", [],
                     "accepted", 16002, 3.0),
    "list_literal": ("d = [" + ", ".join(str(i) for i in range(8000)) + "]\n", [],
                     "accepted", 8002, 3.0),
    "literal_cut": ("d = {" + ", ".join(f'"k{i}": {i}' for i in range(8000)) + "}\n",
                    ["--budget", "100"], "budget_spent", 100, 3.0),
    # About twice comp.py: a pinned budget stops it within the time. The steps it takes up to
    # the stop depend on the transfers, so they aren't pinned.
    "doubled_comp": (doubled_comp(), ["--budget", "300000", "--status-only"], "budget_spent",
                     None, 60.0),
    # The same at the default budget, which it spends: the time of the slowest run that the
    # budget allows, with a generous limit.
    "doubled_comp_default": (doubled_comp(), ["--status-only"], "budget_spent", None, 60.0),
    # A dict with 8000 literal keys, and stores through a key that may be any of them: each store
    # joins into the cells of the keys it may hit.
    "literal_keys": (literal_keys(8000), ["--status-only"], "accepted", None, 10.0),
    # The same with 100 stores: each key's cell gets a new literal at each store, and the cap on
    # a cell's literals (`litCap`) keeps the time linear in the stores.
    "literal_key_stores": (literal_keys(8000, 100), ["--status-only"], "accepted", None, 5.0),
    # Functions that each call the level below twice: the run spends the whole default budget.
    "calls": ("def g0() -> int:\n    return 0\n\n\n" + "".join(
        f"def g{i}() -> int:\n    return g{i - 1}() + g{i - 1}()\n\n\n" for i in range(1, 30))
        + "r = g29()\n", ["--status-only"], "budget_spent", 1000000, 30.0),
}


def budget_failures() -> list[str]:
    """The generated programs whose run reports the wrong status or steps, or takes too long."""
    failures = []
    for name, (source, extra, status, steps, bound) in BUDGET_PROGRAMS.items():
        with tempfile.TemporaryDirectory() as directory:
            path = os.path.join(directory, f"{name}.py")
            with open(path, "w", encoding="utf-8") as handle:
                handle.write(source)
            ast_path = paths.make_analyzer_input(path, os.path.join(directory, name))
            log_path = os.path.join(directory, "log.json")
            start = child_cpu_seconds()
            try:
                subprocess.run([paths.PYLATE, ast_path, "--src", path, "-o", log_path, *extra],
                               check=True, capture_output=True, timeout=HANG_FACTOR * bound)
            except subprocess.TimeoutExpired:
                failures.append(f"budget program {name}: stopped after {HANG_FACTOR * bound} s "
                                "on the clock")
                continue
            seconds = child_cpu_seconds() - start
            TIMED.append((name, seconds, bound))
            with open(log_path, encoding="utf-8") as handle:
                log = json.load(handle)
        if log["status"] != status:
            failures.append(f"budget program {name}: {log['status']}, expected {status}")
        if steps is not None and log.get("steps") != steps:
            failures.append(f"budget program {name}: {log.get('steps')} steps, expected {steps}")
        if seconds > bound:
            failures.append(f"budget program {name}: {seconds:.1f} s of CPU time, more than "
                            f"{bound} s")
    return failures


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verbose", action="store_true")
    parser.add_argument("--bless", action="store_true",
                        help="rewrite the manifest from what the checker does now")
    parser.add_argument("--jobs", type=int, default=paths.default_jobs())
    args = parser.parse_args()

    paths.guard(binary=True, corpus_dir=True)
    programs = corpus_programs()
    with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
        actual = {r["key"]: r for r in pool.map(admission_of, programs)}

    if args.bless:
        with open(MANIFEST, encoding="utf-8") as handle:
            existing = json.load(handle)
        existing["programs"] = {
            key: ({"admission": "rejected", "violations": r["violations"]}
                  if r["admission"] == "rejected" else {"admission": "accepted"})
            for key, r in sorted(actual.items())}
        with open(MANIFEST, "w", encoding="utf-8") as handle:
            json.dump(existing, handle, indent=1, sort_keys=True)
            handle.write("\n")
        print(f"blessed {len(actual)} admission expectations")
        return 0

    with open(MANIFEST, encoding="utf-8") as handle:
        expected = json.load(handle)["programs"]

    failures: list[str] = speed_failures() + budget_failures()
    for key in sorted(set(expected) | set(actual)):
        want, got = expected.get(key), actual.get(key)
        if want is None:
            failures.append(f"{key}: in the corpus but not the manifest")
            continue
        if got is None:
            failures.append(f"{key}: in the manifest but not the corpus")
            continue
        if want["admission"] != got["admission"]:
            failures.append(
                f"{key}: manifest says {want['admission']}, "
                f"checker says {got['admission']}"
                + (f" ({', '.join(got.get('violations', []))})"
                   if got["admission"] == "rejected" else ""))
            continue
        if want["admission"] == "rejected":
            # The rule *set* has to match. A rejection for a different reason is
            # not the expectation being met, even though the verdict agrees.
            missing = sorted(set(want["violations"]) - set(got["violations"]))
            extra = sorted(set(got["violations"]) - set(want["violations"]))
            if missing or extra:
                detail = []
                if missing:
                    detail.append(f"no longer reports {', '.join(missing)}")
                if extra:
                    detail.append(f"now also reports {', '.join(extra)}")
                failures.append(f"{key}: rejected, but {'; '.join(detail)}")
        elif args.verbose:
            print(f"ok  {key}")

    rejected = sum(1 for v in expected.values()
                   if v["admission"] == "rejected")
    print(f"{len(programs)} programs: {rejected} must be rejected, "
          f"{len(programs) - rejected} must be accepted")
    for failure in failures:
        print(f"FAIL {failure}")
    if not programs:
        print("FAIL no corpus programs found -- nothing was checked")
        return 1
    # The summary, the line that gates.py shows, says how close the slowest timed program came to
    # its bound.
    slowest = max(TIMED, key=lambda t: t[1] / t[2], default=None)
    print(f"{len(failures)} admission expectations violated"
          + (f"; slowest timed: {slowest[0]}, {100 * slowest[1] / slowest[2]:.0f}% of "
             f"{slowest[2]:g} CPU s" if slowest else ""))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
