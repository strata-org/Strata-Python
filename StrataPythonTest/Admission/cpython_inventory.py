"""Print CPython 3.12's attributes of the types that the admission pass's member rules consider.

For each type, one line: the type's key, then one field per class of its MRO that owns some of
its non-dunder attributes, as `owner:name name ...`. A class owns the names of its `vars()`, and
a type also owns the attributes that a sample instance holds in its `__dict__`. A typing alias,
e.g. `List[int]`, forwards the names that it lacks to its origin, e.g. `list`, which has its own
line. A key is a builtin type's `__name__`, or `module.qualname` for another type. Then, for each
class method and static method among those attributes, one line `kind`, `owner.name` and
`classmethod` or `staticmethod`. The admission pass's table
(`StrataPython/Admission/Inventory.lean`) must print the same lines (`AdmissionTest`).

    python3.12 StrataPythonTest/Admission/cpython_inventory.py
"""
import builtins
import dataclasses
import json
import sys
import types
import typing


def _generator():
    yield 1


class _K:
    def m(self):
        pass


class _G:
    """A class with `__getitem__` and no `__iter__`: its iterator is CPython's sequence iterator."""

    def __getitem__(self, i):
        raise IndexError


def _traceback():
    try:
        raise ValueError
    except ValueError as e:
        return e.__traceback__


#: A sample value of each type, besides the exception classes, which `EXCEPTIONS` lists.
SAMPLES = [
    None, True, 1, 1.0, 1j, "a", b"a", [1], (1,), {1: 2}, {1}, frozenset([1]), range(1),
    {}.keys(), {}.values(), {}.items(), property(), int, lambda: 0, len, _K().m, (1).__add__,
    str.join, int.__add__, dict.__dict__["fromkeys"], BaseException.__dict__["args"],
    SystemExit.__dict__["code"], classmethod(len), staticmethod(len), super(int, 1),
    enumerate([]), zip(), map(len, []), filter(None, []), reversed((1,)), ..., NotImplemented,
    (x for x in []), iter([]), reversed([]), iter(()), iter("a"), iter("é"), iter(set()),
    iter(_G()), iter({}), iter({}.values()), iter({}.items()), reversed({}), reversed({}.values()),
    reversed({}.items()), iter(range(1)), iter(range(2 ** 64)), iter(b""),
    sys.version_info, sys.flags, sys.float_info, sys.int_info, sys.hash_info,
    json.JSONDecodeError("m", "d", 0), dataclasses.FrozenInstanceError(),
    typing.List, typing.List[int], typing.Tuple, typing.Tuple[int], typing.Optional,
    typing.Optional[int], typing.Union[int, str], typing.Literal, typing.Literal[1],
    typing.Annotated[int, 1],
    typing.Any, list[int], int | str, _traceback(),
]

#: The builtin exception classes that an admitted program may hold an instance of: all but the
#: exception groups, which only `except*` and asyncio make, and `ImportError` and
#: `ModuleNotFoundError`, which `CONDITIONAL` lists.
EXCEPTIONS = [v for v in vars(builtins).values() if isinstance(v, type) and
              issubclass(v, BaseException) and
              v not in (BaseExceptionGroup, ExceptionGroup, ImportError, ModuleNotFoundError)]

#: The samples of the types that join a program's type set only under a condition.
CONDITIONAL = [bytearray(), memoryview(b""), ImportError(), ModuleNotFoundError()]


def key(t: type) -> str:
    if t.__module__ == "builtins":
        return t.__name__
    return f"{t.__module__}.{t.__qualname__}"


def is_dunder(n: str) -> bool:
    return len(n) > 4 and n.startswith("__") and n.endswith("__")


def line(t: type, sample) -> str:
    owners: dict[str, list[str]] = {}
    seen: set[str] = set()
    for c in t.__mro__:
        for n in sorted(vars(c)):
            if is_dunder(n) or n in seen:
                continue
            seen.add(n)
            owners.setdefault(key(c), []).append(n)
    # A `list[int]` forwards its other attributes to its origin, `list`, which the table holds.
    if not isinstance(sample, (type, types.GenericAlias)):
        own = owners.setdefault(key(t), [])
        for n in sorted(getattr(sample, "__dict__", {})):
            if not is_dunder(n) and n not in seen:
                seen.add(n)
                own.append(n)
        own.sort()
    fields = [f"{o}:{' '.join(ns)}" for o, ns in owners.items() if ns]
    return "\t".join([key(t)] + fields)


def kinds(t: type) -> dict[str, str]:
    """The class and static methods among the non-dunder attributes of `t`'s MRO, by
    `owner.name`."""
    out = {}
    for c in t.__mro__:
        for n, v in vars(c).items():
            if is_dunder(n):
                continue
            if isinstance(v, (classmethod, types.ClassMethodDescriptorType)):
                out[f"{key(c)}.{n}"] = "classmethod"
            elif isinstance(v, staticmethod):
                out[f"{key(c)}.{n}"] = "staticmethod"
    return out


def all_keys() -> set[str]:
    """The keys of every type that the table holds."""
    return {key(type(s)) for s in SAMPLES + [e.__new__(e) for e in EXCEPTIONS] + CONDITIONAL}


def main() -> None:
    lines = {}
    methods = {}
    for s in SAMPLES + [e.__new__(e) for e in EXCEPTIONS] + CONDITIONAL:
        lines.setdefault(key(type(s)), line(type(s), s))
        methods.update(kinds(type(s)))
    for k in sorted(lines):
        print(lines[k])
    for k in sorted(methods):
        print(f"kind\t{k}\t{methods[k]}")


if __name__ == "__main__":
    main()
