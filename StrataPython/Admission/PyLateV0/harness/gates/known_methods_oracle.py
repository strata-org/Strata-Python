"""Check `Tables.knownMethods` against CPython's own method surface.

The list is hand-maintained, and a hand-maintained inventory drifts. It drifted:
`bytes` carried 40 names where CPython has 42, so `fromhex` and `maketrans` were
not modelled *and* not counted as unmodelled -- invisible rather than declared,
which is the failure the `unmodeled-surface` condition exists to prevent. The
same file already records a stale count of opaque methods discovered the same way.

CPython is the oracle here as everywhere else, so this compares against
`dir(builtin)` rather than against a stub package, restricted to callable members
because a property is an attribute read and not a method. A name CPython has and the
table lacks is a gap that reports as nothing; a name the table has and CPython
lacks is a rule for a method that does not exist.

It also checks `builtinDunders` against every underscore name `dir` gives: a dunder
missing there would be claimed a guaranteed AttributeError.

Run: python3.13 tests/known_methods_oracle.py
"""
from __future__ import annotations

import os
import re
import sys

import sys as _sys, os as _os
_sys.path.insert(0, _os.path.dirname(_os.path.dirname(_os.path.abspath(__file__))))
import paths
paths.on_path()
HERE = paths.CORPUS
TABLES = paths.METHOD_INVENTORY

#: The tag whose Lean name maps to each builtin type. Only the types whose
#: method surface `knownMethods` claims to enumerate are listed; `tobj` and the
#: view tags are program-defined or synthesised and have no CPython counterpart.
TAGS = {
    "tbool": bool,
    "tint": int,
    "tfloat": float,
    "tcomplex": complex,
    "tstr": str,
    "tbytes": bytes,
    "tlist": list,
    "tdict": dict,
    "tset": set,
    "ttuple": tuple,
    "trange": range,
}


def table_methods(source: str, tag: str) -> list[str] | None:
    """The names `knownMethods` lists for one tag, or None if it has no arm."""
    marker = f"| .{tag} =>"
    if marker not in source:
        return None
    start = source.index(marker)
    end = source.index("]", start)
    return sorted(set(re.findall(r'"([a-z_0-9]+)"', source[start:end])))


#: The tags `builtinDunders` covers, beyond `TAGS`.
DUNDER_TAGS = {**TAGS, "tnone": type(None), "tnotimpl": type(NotImplemented),
               "tgen": type(x for x in [])}


def lean_list(text: str) -> list[str]:
    """The string literals of the first `[...]` in `text`."""
    start = text.index("[")
    return sorted(set(re.findall(r'"([A-Za-z_0-9]+)"', text[start:text.index("]", start)])))


def table_dunders(source: str) -> dict[str, list[str]]:
    """`objectDunders` plus each arm of `builtinDunders`, per tag."""
    base = lean_list(source[source.index("def objectDunders"):])
    body = source[source.index("def builtinDunders"):]
    body = body[:body.index("| _ =>")]
    out: dict[str, list[str]] = {}
    for arm in re.finditer(r"\| ((?:\.t[a-z]+ \| )*\.t[a-z]+) =>", body):
        names = lean_list(body[arm.end():])
        for tag in re.findall(r"\.(t[a-z]+)", arm.group(1)):
            out[tag] = sorted(set(base) | set(names))
    return out


def main() -> int:
    with open(TABLES) as handle:
        source = handle.read()

    failures: list[str] = []
    for tag, builtin in sorted(TAGS.items()):
        listed = table_methods(source, tag)
        if listed is None:
            print(f"  {tag:8} no arm in knownMethods, skipped")
            continue
        # Callable members only. `range.start`, `.step` and `.stop` are
        # properties, so they are attribute reads rather than methods and
        # `knownMethods` is right to omit them; comparing against every public
        # member reported those three as drift on this gate's first run.
        actual = sorted(n for n in dir(builtin)
                        if not n.startswith("_")
                        and callable(getattr(builtin, n, None)))
        missing = [n for n in actual if n not in listed]
        extra = [n for n in listed if n not in actual]
        status = "ok" if not missing and not extra else "DRIFT"
        print(f"  {tag:8} table {len(listed):3}  CPython {len(actual):3}  {status}")
        if missing:
            failures.append(
                f"{tag}: CPython has {missing} which the table does not list, "
                "so they are neither modelled nor counted as unmodelled")
        if extra:
            failures.append(
                f"{tag}: the table lists {extra} which CPython does not have")

    # The dunder surface: every underscore name `dir` gives, callable or not. A name
    # CPython has and the table lacks would be claimed a guaranteed AttributeError.
    dunders = table_dunders(source)
    for tag, builtin in sorted(DUNDER_TAGS.items()):
        listed = dunders.get(tag, sorted(lean_list(source[source.index("def objectDunders"):])))
        actual = sorted(n for n in dir(builtin) if n.startswith("_"))
        missing = [n for n in actual if n not in listed]
        extra = [n for n in listed if n not in actual]
        print(f"  {tag:8} dunders {len(listed):3}  CPython {len(actual):3}  "
              f"{'ok' if not missing and not extra else 'DRIFT'}")
        if missing:
            failures.append(f"{tag}: CPython has dunders {missing} which builtinDunders lacks")
        if extra:
            failures.append(f"{tag}: builtinDunders lists {extra} which CPython does not have")

    # The class and static methods other than dunders: a call through the type takes no
    # instance first. `builtinClassMethods` arms name one or more tags, as `builtinDunders`'s do.
    import inspect
    body = source[source.index("def builtinClassMethods"):]
    body = body[:body.index("| _ =>")]
    class_methods: dict[str, list[str]] = {}
    for arm in re.finditer(r"\| ((?:\.t[a-z]+ \| )*\.t[a-z]+) =>", body):
        names = lean_list(body[arm.end():])
        for tag in re.findall(r"\.(t[a-z]+)", arm.group(1)):
            class_methods[tag] = names
    for tag, builtin in sorted(TAGS.items()):
        listed = class_methods.get(tag, [])
        actual = sorted(n for n in dir(builtin) if not n.startswith("_") and type(
            inspect.getattr_static(builtin, n)).__name__ in
            ("classmethod_descriptor", "classmethod", "staticmethod"))
        if listed != actual:
            failures.append(f"builtinClassMethods {tag} lists {listed}, CPython has {actual}")
    print(f"  class methods {len(TAGS):3}  "
          f"{'ok' if not any(f.startswith('builtinClassMethods') for f in failures) else 'DRIFT'}")

    # The attributes an instance of each builtin exception class has, besides dunders and
    # object's: the common ones plus the class's own arm of `exceptionAttrsOf`.
    import builtins
    body = source[source.index("def exceptionAttrsOf"):]
    body = body[:body.index("| _ =>")]
    common = lean_list(body)
    arms: dict[str, list[str]] = {}
    for arm in re.finditer(r'\| ((?:"[A-Za-z]+" \| )*"[A-Za-z]+") =>', body):
        names = lean_list(body[arm.end():])
        for cls in re.findall(r'"([A-Za-z]+)"', arm.group(1)):
            arms[cls] = names
    exc_source = open(os.path.join(os.path.dirname(TABLES), "..", "Syntax", "ClassTable.lean")).read()
    exc_names = ["BaseException"] + re.findall(r'\("([A-Za-z]+)", "[A-Za-z]+"\)', exc_source)
    bad = 0
    import dataclasses
    for cls in exc_names:
        # The analysis takes the union over the class's MRO, as here.
        klass = getattr(builtins, cls, None) or getattr(dataclasses, cls)
        listed = sorted(set(common).union(*(arms.get(k.__name__, []) for k in klass.__mro__)))
        actual = sorted(n for n in dir(klass)
                        if n not in dir(object) and not (n.startswith("__") and n.endswith("__")))
        if listed != actual:
            bad += 1
            failures.append(f"exceptionAttrsOf {cls} lists {listed}, CPython has {actual}")
    print(f"  exception classes {len(exc_names):3}  {'ok' if bad == 0 else 'DRIFT'}")

    if failures:
        print()
        for failure in failures:
            print(f"FAIL {failure}")
        return 1
    print(f"\nknownMethods matches CPython {sys.version.split()[0]} "
          f"for {len(TAGS)} builtin types")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
