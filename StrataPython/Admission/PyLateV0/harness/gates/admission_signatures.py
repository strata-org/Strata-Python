#!/usr/bin/env python3
"""Check the admission pass's signatures of its admitted builtins against CPython 3.12's.

The admission pass's list of builtins (`StrataPython/Admission/Builtins.lean`) gives each callable
the forms of a call that it admits, and rejects a call that binds none of them. This gate checks
every entry, as `admissionSignatures` prints them: the builtins and the builtin types' methods
that PyLate v0's rules model, the builtins that a row of the restrictions document admits, the
constructors of the exception classes, the exception methods `add_note` and `with_traceback`, and
the callables of `sys` and `json`. CPython's signature of a builtin or of a builtin type's method
comes from `NO_TEXT_SIGNATURE` below, or else from PyLate v0's signature oracle
(`signature_oracle.py`), which reads `inspect.signature` and probes a method without a text
signature by calls on a fresh receiver. One method, `generator.throw`, admits fewer forms than
CPython's without a flag that says so (`UNFLAGGED_NARROWER`).

Each form must be CPython's signature, as `inspect.signature` gives it or, for a builtin without a
text signature, as `NO_TEXT_SIGNATURE` writes it from CPython 3.12's documentation. A builtin that
the list marks as admitting only some of CPython's forms (`narrower`) must admit forms narrower
than CPython's, which `NARROWER` gives (`narrower_than`). A function of `sys` or `json` so marked
must admit exactly the forms of `MODULE_FORMS`, each narrower than its `inspect.signature`, so
that the list can't admit a keyword that the pass doesn't, e.g. json.loads's `cls`. Independently
of these tables, the gate calls each callable in CPython 3.12 in
the shapes that each form gives: every call that the form binds must not fail as an arity or a
keyword error, and, for a form that is CPython's whole signature, a call with a missing argument,
an extra positional argument or an unknown keyword must fail so. The constructors of the
exception classes have no text signature, so these calls alone check them.

    python3.12 StrataPython/Admission/PyLateV0/harness/gates/admission_signatures.py
"""
from __future__ import annotations

import builtins
import contextlib
import importlib
import inspect
import io
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import signature_oracle as oracle  # noqa: E402
from signature_oracle import (  # noqa: E402
    ARITY_ERROR, KINDS, K, P, PK, comparable, narrower_than)

import paths  # noqa: E402

ADMISSION_SIGNATURES = os.path.join(paths.BIN, "admissionSignatures")

#: How CPython words an error about a call's keywords, or about positional arguments that a callable
#: doesn't take.
KEYWORD_ERROR = re.compile(r"unexpected keyword argument|takes no keyword arguments|"
                           r"takes no positional arguments|"
                           r"invalid keyword argument|positional-only arguments passed as keyword|"
                           r"missing \d+ required|must have at least \w+ arguments?")

#: CPython 3.12's signatures of the admitted callables that have no `__text_signature__`, as
#: `(parameters, varPos, varKw)`, each parameter `(name, kind, required)`.
NO_TEXT_SIGNATURE: dict[str, tuple[list[tuple[str, str, bool]], bool, bool]] = {
    "str": ([("object", PK, False), ("encoding", PK, False), ("errors", PK, False)], False, False),
    "getattr": ([("object", P, True), ("name", P, True), ("default", P, False)], False, False),
    "frozenset": ([("iterable", P, False)], False, False),
    "zip": ([("strict", K, False)], True, False),
    "map": ([("function", P, True), ("iterable", P, True)], True, False),
    "filter": ([("function", P, True), ("iterable", P, True)], False, False),
    "classmethod": ([("function", P, True)], False, False),
    "staticmethod": ([("function", P, True)], False, False),
    "property.setter": ([("fset", P, True)], False, False),
    "BaseException.add_note": ([("note", P, True)], False, False),
    "BaseException.with_traceback": ([("tb", P, True)], False, False),
    "min": ([("iterable", P, True), ("default", K, False), ("key", K, False)], False, False),
    "max": ([("iterable", P, True), ("default", K, False), ("key", K, False)], False, False),
    "type": ([("object", P, True)], False, False),
    "super": ([("type", P, False), ("object_or_type", P, False)], False, False),
}

#: The builtins whose admitted forms are only some of CPython's, with CPython 3.12's forms.
NARROWER: dict[str, list[tuple[list[tuple[str, str, bool]], bool, bool]]] = {
    "min": [([("iterable", P, True), ("key", K, False)], False, False),
            ([("iterable", P, True), ("default", K, True), ("key", K, False)], False, False),
            ([("arg1", P, True), ("arg2", P, True), ("key", K, False)], True, False)],
    "max": [([("iterable", P, True), ("key", K, False)], False, False),
            ([("iterable", P, True), ("default", K, True), ("key", K, False)], False, False),
            ([("arg1", P, True), ("arg2", P, True), ("key", K, False)], True, False)],
    "type": [([("object", P, True)], False, False),
             ([("name", P, True), ("bases", P, True), ("dict", P, True)], False, True)],
    "iter": [([("object", P, True)], False, False),
             ([("object", P, True), ("sentinel", P, True)], False, False)],
    "super": [([], False, False), ([("type", P, True)], False, False),
              ([("type", P, True), ("object_or_type", P, True)], False, False)],
}

#: The forms that the pass admits of each function of `sys` or `json` whose admitted forms are
#: only some of CPython's: no keyword that takes a callback or a class, e.g. json.loads's `cls` or
#: `object_hook`, or json.dumps's `default`, whose code no rule sees.
MODULE_FORMS: dict[str, list[tuple[list[tuple[str, str, bool]], bool, bool]]] = {
    "json.loads": [([("s", PK, True)], False, False)],
    "json.dumps": [([("obj", PK, True)], False, False)],
}

#: The methods whose admitted forms are only some of CPython's, though the list has no flag that
#: says so (a method has none), with CPython 3.12's forms: `generator.throw` admits `typ` and `val`
#: but not `tb`, as PyLate v0's rule does. A read of a method other than as a callee would pass
#: the forms that the list leaves out, but the pass rejects every generator (`generator`).
UNFLAGGED_NARROWER: dict[str, list[tuple[list[tuple[str, str, bool]], bool, bool]]] = {
    "generator.throw": [([("typ", P, True), ("val", P, False), ("tb", P, False)], False, False)],
}

#: The modules whose callables the list holds.
MODULES = ("json", "sys")

#: The value of every argument of a probing call: an empty list, which most parameters accept or
#: reject only by its type, after CPython has bound the call.
ARG: list = []


def list_signatures():
    out = subprocess.run([ADMISSION_SIGNATURES], capture_output=True, text=True,
                         check=True).stdout
    forms: dict[str, list] = {}
    narrower: dict[str, bool] = {}
    for line in out.splitlines():
        key, params, var_pos, var_kw, narrow = line.split("\t")
        parameters = []
        for p in filter(None, params.split(",")):
            name, kind, required = p.split(":")
            parameters.append((name, kind, required == "required"))
        forms.setdefault(key, []).append((parameters, var_pos == "true", var_kw == "true"))
        narrower[key] = narrow == "true"
    return forms, narrower


#: The receivers of the builtin types' methods, by the owner names of the list, as PyLate v0's
#: signature oracle names them.
RECEIVERS = {"list": "list", "set": "set", "dict": "dict", "str": "str", "bytes": "bytes",
             "tuple": "tuple", "range": "range", "generator": "gen"}


def oracle_key(key: str) -> str:
    """`key` as PyLate v0's signature oracle names it, e.g. `gen.throw` for `generator.throw`."""
    head, dot, rest = key.partition(".")
    return f"{RECEIVERS[head]}.{rest}" if dot and head in RECEIVERS else key


def callee(key: str):
    """A fresh callable for `key`: a builtin, a method of a fresh receiver, or a module's member."""
    head, dot, rest = key.partition(".")
    if not dot:
        return getattr(builtins, key)
    if head in MODULES:
        return getattr(importlib.import_module(head), rest)
    if head in RECEIVERS:
        return getattr(oracle.SAMPLES[RECEIVERS[head]](), rest)
    if head == "property":
        return getattr(property(), rest)
    if head == "BaseException":
        return getattr(ValueError("x"), rest)
    raise KeyError(key)


def is_exception(key: str) -> bool:
    value = builtins.__dict__.get(key)
    return isinstance(value, type) and issubclass(value, BaseException)


def inspected(key: str):
    """CPython's signature of `key`, from `NO_TEXT_SIGNATURE` or `inspect.signature`, or, for a
    builtin or a builtin type's method, as PyLate v0's signature oracle gives it, which also probes a
    method without a text signature by calls on a fresh receiver."""
    if key in NO_TEXT_SIGNATURE:
        return NO_TEXT_SIGNATURE[key]
    head, dot, _ = key.partition(".")
    if not dot or head in RECEIVERS:
        return oracle.cpython_signature(oracle_key(key))
    signature = inspect.signature(callee(key))
    parameters, var_pos, var_kw = [], False, False
    for name, p in signature.parameters.items():
        if p.kind == inspect.Parameter.VAR_POSITIONAL:
            var_pos = True
        elif p.kind == inspect.Parameter.VAR_KEYWORD:
            var_kw = True
        else:
            parameters.append((name, KINDS[p.kind], p.default is inspect.Parameter.empty))
    return parameters, var_pos, var_kw


def outcome(key: str, args: list, kwargs: dict) -> str | None:
    """None if the call binds in CPython 3.12, else the TypeError's message about its arity or
    keywords. Any other outcome binds: a TypeError about an argument's value, or any error that the
    callee's code raises after the call bound."""
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            callee(key)(*args, **kwargs)
    except TypeError as error:
        text = str(error)
        # An error that the callee's own code raises, e.g. inside a Python `__init__`, comes from a
        # deeper frame; the binding's error comes from this one.
        here = error.__traceback__ is not None and error.__traceback__.tb_next is None
        if here and (ARITY_ERROR.search(text) or KEYWORD_ERROR.search(text)):
            return text
    except Exception:  # noqa: BLE001 - the call bound
        pass
    return None


def shapes(form):
    """The calls that `form` binds, and those that it doesn't, as (args, kwargs)."""
    params, var_pos, var_kw = form
    positional = [p for p in params if p[1] != K]
    required_pos = [p for p in positional if p[2]]
    keyword_only = [p for p in params if p[1] == K]
    required_kw = {p[0]: ARG for p in keyword_only if p[2]}
    binds = [([ARG] * len(required_pos), dict(required_kw)),
             ([ARG] * len(positional), {p[0]: ARG for p in keyword_only})]
    # Each parameter that a call may pass by keyword, and the required ones after it, by keyword.
    for i, p in enumerate(positional):
        if p[1] == PK:
            binds.append(([ARG] * i, {q[0]: ARG for q in positional[i:] if q[2] or q is p} |
                          required_kw))
    if var_pos:
        binds.append(([ARG] * (len(positional) + 1), dict(required_kw)))
    if var_kw:
        binds.append(([ARG] * len(required_pos), required_kw | {"zzz": ARG}))
    fails = []
    if required_pos:
        fails.append(([ARG] * (len(required_pos) - 1), dict(required_kw)))
    if not var_pos:
        fails.append(([ARG] * (len(positional) + 1), dict(required_kw)))
    if not var_kw:
        fails.append(([ARG] * len(required_pos), required_kw | {"zzz": ARG}))
    for p in positional:
        if p[1] == P and not var_kw:
            fails.append(([], {p[0]: ARG}))
    return binds, fails


def main() -> int:
    problems = []
    forms, narrower = list_signatures()
    if not forms:
        problems.append(f"{ADMISSION_SIGNATURES} printed no signature")
    for key, signatures in forms.items():
        module_member = key.partition(".")[0] in MODULES
        if narrower[key] and module_member:
            admitted = MODULE_FORMS.get(key)
            if admitted is None:
                problems.append(f"{key}: the list marks it narrower, but MODULE_FORMS has no forms")
                continue
            for form in admitted:
                if not narrower_than(form, inspected(key)):
                    problems.append(f"{key}: MODULE_FORMS admits {form}, which is not narrower "
                                    f"than CPython's {inspected(key)}")
            for signature in signatures:
                if comparable(signature) not in [comparable(form) for form in admitted]:
                    problems.append(f"{key}: the list admits {signature}, which is none of the "
                                    f"forms of MODULE_FORMS {admitted}")
        elif narrower[key] or key in UNFLAGGED_NARROWER:
            cpython_forms = NARROWER.get(key) or UNFLAGGED_NARROWER.get(key)
            if cpython_forms is None:
                problems.append(f"{key}: the list marks it narrower, but NARROWER has no forms")
                continue
            for signature in signatures:
                if not any(narrower_than(signature, form) for form in cpython_forms):
                    problems.append(f"{key}: the list admits {signature}, which is narrower than "
                                    f"none of CPython's forms {cpython_forms}")
        elif key in NARROWER or key in MODULE_FORMS:
            problems.append(f"{key}: NARROWER or MODULE_FORMS has forms, but the list doesn't mark "
                            "it narrower")
        elif len(signatures) != 1:
            problems.append(f"{key}: the list admits {len(signatures)} forms but doesn't mark "
                            "it narrower")
        elif not is_exception(key):
            try:
                expected = inspected(key)
            except (ValueError, KeyError, AttributeError) as error:
                problems.append(f"{key}: CPython's signature is unknown ({error}); add it to "
                                "NO_TEXT_SIGNATURE")
                continue
            if comparable(signatures[0]) != comparable(expected):
                problems.append(f"{key}: the list has {signatures[0]}, CPython has {expected}")
        for signature in signatures:
            binds, fails = shapes(signature)
            for args, kwargs in binds:
                error = outcome(key, args, kwargs)
                if error is not None:
                    problems.append(f"{key}: the form {signature} binds {len(args)} positional "
                                    f"arguments and {sorted(kwargs)}, but CPython raises: {error}")
            if narrower[key] or key in UNFLAGGED_NARROWER:
                continue
            for args, kwargs in fails:
                if outcome(key, args, kwargs) is None:
                    problems.append(f"{key}: the form {signature} doesn't bind {len(args)} "
                                    f"positional arguments and {sorted(kwargs)}, but CPython does")
    for problem in problems:
        print(problem)
    print(f"{sum(len(v) for v in forms.values())} admitted forms of {len(forms)} callables, "
          f"{len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
