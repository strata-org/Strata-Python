#!/usr/bin/env python3
"""Check every builtin rule's signature against CPython's.

A rule binds a call's arguments with its signature before it runs, and a call
that doesn't bind raises TypeError. That TypeError is only right if the rule's
signature is CPython's: a keyword the rule doesn't know, e.g. `s.split(maxsplit=1)`
when the rule declares `maxsplit` positional-only, would be a TypeError that
CPython never raises.

So this gate compares each rule's signature (`pylate --dump-signatures`) with the
one `inspect.signature` gives for the builtin. The parameters must agree in
order, kind and whether they are required; the names must agree too, except for
positional-only parameters, which no call can name. A builtin without a text
signature is compared with `NO_TEXT_SIGNATURE`, written from CPython 3.12's
documentation and checked by calls in `NO_TEXT_SIGNATURE_PROBES`. A method
without a text signature and without an entry there takes no keywords, which a
call with a stray keyword confirms, and the counts of positional arguments that
CPython doesn't reject as an arity error are its arity.

Some builtins accept more forms than their rule models, e.g. `str(b, "utf-8")`,
`iter(f, sentinel)` or `g.throw(type, value, traceback)`. Their rules are listed in
`NARROWER`, with CPython's forms: the rule's signature must be narrower than one of
the forms (every call that it binds, the form binds the same way), and PyLate files
`unmodelled-success` when a call doesn't bind, so the TypeError there is never
certain.

    python3.12 StrataPython/Admission/PyLateV0/harness/gates/signature_oracle.py
"""
from __future__ import annotations

import builtins
import contextlib
import inspect
import io
import re
import subprocess
import sys

import sys as _sys, os as _os
_sys.path.insert(0, _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))
import paths
paths.on_path()
PYLATE = paths.PYLATE

def _generator():
    yield 1


RECEIVERS = {
    "list": list, "set": set, "dict": dict, "str": str, "bytes": bytes,
    "tuple": tuple, "range": range, "gen": type(_generator()),
}

#: A fresh receiver of each type, for the probing calls.
SAMPLES = {
    "list": lambda: [1], "set": lambda: {1}, "dict": lambda: {1: 2}, "str": lambda: "a",
    "bytes": lambda: b"a", "tuple": lambda: (1,), "range": lambda: range(3),
    "gen": _generator,
}

#: How CPython words an arity error, as opposed to an error about an argument's type.
ARITY_ERROR = re.compile(r"takes no arguments|takes exactly|expected (at most|at least)? ?\d+ "
                         r"arguments?|takes at (most|least)|takes \d+ positional|missing required"
                         r"|takes no keyword arguments|takes exactly one argument"
                         r"|expected \d+ arguments?")

P, PK, K = "positionalOnly", "positionalOrKeyword", "keywordOnly"

#: CPython 3.12's signatures of the builtins that have no `__text_signature__`, as
#: `(parameters, varPos, varKw)`, each parameter `(name, kind, required)`.
NO_TEXT_SIGNATURE: dict[str, tuple[list[tuple[str, str, bool]], bool, bool]] = {
    "print": ([("sep", K, False), ("end", K, False), ("file", K, False),
               ("flush", K, False)], True, False),
    "range": ([("start", P, True), ("stop", P, False), ("step", P, False)], False, False),
    "next": ([("iterator", P, True), ("default", P, False)], False, False),
    "set": ([("iterable", P, False)], False, False),
    "list": ([("iterable", P, False)], False, False),
    "tuple": ([("iterable", P, False)], False, False),
    "dict.pop": ([("key", P, True), ("default", P, False)], False, False),
    "dict.get": ([("key", P, True), ("default", P, False)], False, False),
    "dict.setdefault": ([("key", P, True), ("default", P, False)], False, False),
    "dict.update": ([("other", P, False)], False, True),
    "dict.fromkeys": ([("iterable", P, True), ("value", P, False)], False, False),
    "str.format": ([], True, True),
    "gen.throw": ([("typ", P, True), ("val", P, False), ("tb", P, False)], False, False),
    "dict": ([("mapping", P, False)], False, True),
    "bytes.hex": ([("sep", PK, False), ("bytes_per_sep", PK, False)], False, False),
}

#: Calls that pin `NO_TEXT_SIGNATURE`: each must succeed, or raise TypeError when
#: marked so, on CPython 3.12.
NO_TEXT_SIGNATURE_PROBES = [
    ("print(sep='', end='', flush=False)", True),
    ("print(1, 2, file=None)", True),
    ("range(1)", True), ("range(1, 2, 1)", True), ("range(stop=1)", False),
    ("next(iter([1]), 0)", True), ("next(iter([1]), default=0)", False),
    ("set([1])", True), ("set(iterable=[1])", False),
    ("list([1])", True), ("list(iterable=[1])", False),
    ("tuple([1])", True), ("tuple(iterable=[1])", False),
    ("{1: 2}.pop(1, 0)", True), ("{1: 2}.pop(key=1)", False),
    ("{1: 2}.get(1, 0)", True), ("{1: 2}.get(key=1)", False),
    ("{}.setdefault(1, 0)", True), ("{}.setdefault(key=1)", False),
    ("{}.update({1: 2}, a=1)", True), ("{}.update(other={})", True),
    ("dict.fromkeys([1], 0)", True), ("dict.fromkeys(iterable=[1])", False),
    ("'{a}'.format(1, a=2)", True),
    ("b'ab'.hex(':', 1)", True), ("b'ab'.hex(sep=':', bytes_per_sep=1)", True),
    ("b'ab'.hex(':', 1, 2)", False),
    ("dict({1: 2}, a=1)", True), ("dict([(1, 2)])", True), ("dict({}, {})", False),
    ("str(object='a')", True), ("str(b'a', encoding='utf-8', errors='strict')", True),
    ("str(b'a', 'utf-8', 'strict', 1)", False),
    ("iter([1])", True), ("iter(int, 1)", True), ("iter(object=[1])", False),
    ("iter([1], 1, 2)", False),
]

#: The rules whose signature is one of several forms CPython accepts, with CPython
#: 3.12's forms. These are the rules with `exactSignature := false`.
NARROWER: dict[str, list[tuple[list[tuple[str, str, bool]], bool, bool]]] = {
    "gen.throw": [([("typ", P, True), ("val", P, False), ("tb", P, False)], False, False)],
    "str": [([("object", PK, False)], False, False),
            ([("object", PK, False), ("encoding", PK, False), ("errors", PK, False)],
             False, False)],
    "iter": [([("object", P, True)], False, False),
             ([("object", P, True), ("sentinel", P, True)], False, False)],
}


def rule_signatures() -> dict[str, tuple[list[tuple[str, str, bool]], bool, bool]]:
    out = subprocess.run([PYLATE, "--dump-signatures"], capture_output=True, text=True,
                         check=True).stdout
    rules, inexact = {}, set()
    for line in out.splitlines():
        key, params, var_pos, var_kw, exact = line.split("\t")
        if exact == "false":
            inexact.add(key)
        parameters = []
        for p in filter(None, params.split(",")):
            name, kind, required = p.split(":")
            parameters.append((name, kind, required == "required"))
        rules[key] = (parameters, var_pos == "true", var_kw == "true")
    return rules, inexact


def builtin_of(key: str):
    receiver, _, method = key.partition(".")
    if method:
        return getattr(RECEIVERS[receiver], method)
    return getattr(builtins, key)


KINDS = {
    inspect.Parameter.POSITIONAL_ONLY: P,
    inspect.Parameter.POSITIONAL_OR_KEYWORD: PK,
    inspect.Parameter.KEYWORD_ONLY: K,
}


def probed_signature(key: str):
    """The signature of a method without a text signature, from calls on a sample receiver."""
    receiver, _, method = key.partition(".")
    if not method:
        raise ValueError("a function without a text signature")

    def call(*args, **kwargs):
        try:
            getattr(SAMPLES[receiver](), method)(*args, **kwargs)
        except TypeError as error:
            return str(error)
        except Exception:  # noqa: BLE001 - any other outcome means the call bound
            pass
        return None

    keyword = call(zzz=None)
    if keyword is None or "takes no keyword arguments" not in keyword:
        raise ValueError(f"takes keywords ({keyword})")
    accepted = [n for n in range(7)
                if not ARITY_ERROR.search(call(*([None] * n)) or "")]
    if not accepted or accepted != list(range(accepted[0], accepted[-1] + 1)):
        raise ValueError(f"arities {accepted}")
    var_pos = accepted[-1] == 6
    required, total = accepted[0], (accepted[0] if var_pos else accepted[-1])
    parameters = [(f"arg{i}", P, i < required) for i in range(total)]
    return parameters, var_pos, False


def cpython_signature(key: str):
    if key in NO_TEXT_SIGNATURE:
        return NO_TEXT_SIGNATURE[key]
    function = builtin_of(key)
    try:
        signature = inspect.signature(function)
    except ValueError:
        return probed_signature(key)
    parameters, var_pos, var_kw = [], False, False
    method = "." in key
    for i, (name, p) in enumerate(signature.parameters.items()):
        if method and i == 0 and name in ("self", "cls", "type"):
            continue
        if p.kind == inspect.Parameter.VAR_POSITIONAL:
            var_pos = True
        elif p.kind == inspect.Parameter.VAR_KEYWORD:
            var_kw = True
        else:
            parameters.append((name, KINDS[p.kind], p.default is inspect.Parameter.empty))
    return parameters, var_pos, var_kw


def narrower_than(rule, form) -> bool:
    """Whether every call that `rule` binds, `form` binds to the same parameters."""
    (params, var_pos, var_kw), (form_params, form_var_pos, form_var_kw) = rule, form
    if len(params) > len(form_params) or (var_pos and not form_var_pos) or \
            (var_kw and not form_var_kw):
        return False
    accepts = {P: {P, PK}, PK: {PK}, K: {K, PK}}
    for (name, kind, required), (form_name, form_kind, form_required) in zip(params,
                                                                            form_params):
        if form_kind not in accepts[kind] or (form_required and not required):
            return False
        if kind != P and name != form_name:
            return False
    return all(not required for _, _, required in form_params[len(params):])


def comparable(signature):
    parameters, var_pos, var_kw = signature
    return ([(name if kind != P else None, kind, required)
             for name, kind, required in parameters], var_pos, var_kw)


def main() -> int:
    problems = []
    for call, succeeds in NO_TEXT_SIGNATURE_PROBES:
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                eval(call)  # noqa: S307 - fixed probe strings
            ok = True
        except TypeError:
            ok = False
        if ok != succeeds:
            problems.append(f"probe {call}: CPython {'succeeds' if ok else 'raises TypeError'}")
    rules, inexact = rule_signatures()
    if inexact != set(NARROWER):
        problems.append(f"the rules with exactSignature := false are {sorted(inexact)}, "
                        f"NARROWER lists {sorted(NARROWER)}")
    for key, signature in rules.items():
        if key in NARROWER:
            if not any(narrower_than(signature, form) for form in NARROWER[key]):
                problems.append(f"{key}: the rule has {signature}, which is narrower than none "
                                f"of CPython's forms {NARROWER[key]}")
            continue
        try:
            expected = cpython_signature(key)
        except (ValueError, KeyError, AttributeError) as error:
            problems.append(f"{key}: CPython's signature is unknown ({error}); add it to "
                            "NO_TEXT_SIGNATURE")
            continue
        if comparable(signature) != comparable(expected):
            problems.append(f"{key}: the rule has {signature}, CPython has {expected}")
    for problem in problems:
        print(problem)
    print(f"{len(rules)} rule signatures, {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
