#!/usr/bin/env python3
"""Write CPython's symbol-table classification of each Python-on-Dyn test program.

For every `NAME.py` in `DIR`, by default `dyn_tests/` beside this script, writes
`NAME.symtable`: each scope's names, with the scope and the flags CPython's `symtable` module
records for them, then the `__qualname__` of every code object, then of every generator
function, if there is one (a generator expression always is one, and is left out), then of every
class body that makes the implicit `__classdict__` cell, if there is one.
`StrataPythonTestExtra/PyScopeTest.lean` compares these files with
`PyScope.Table.symtableFormat`.

Run it with CPython 3.12 or 3.13, which give the same output:

    python3.12 StrataPythonTest/Dyn/scope_symtable.py [DIR]

3.12 is the reference: it is the first version whose symbol table inlines list, set and
dict comprehensions into the enclosing scope (PEP 709), as the scope pass does.  3.14 is
not accepted: it gives every module, class and function an `__annotate__` scope.

A program that uses `type` statements or type parameters gets a file containing only
`skip`, and is not compared: the scope pass rejects them, and does not model the annotation
scopes CPython creates for them.  A program that this CPython cannot parse is an error, and
no file is written for it.
"""

import ast
import inspect
import symtable
import sys
from pathlib import Path

SCOPES = {
    symtable.LOCAL: "local",
    symtable.GLOBAL_EXPLICIT: "global explicit",
    symtable.GLOBAL_IMPLICIT: "global implicit",
    symtable.FREE: "free",
    symtable.CELL: "cell",
}

# The `DEF_*` and `USE` bits of `Symbol._Symbol__flags`, in the order the dump prints them.
# `DEF_COMP_ITER` and `DEF_COMP_CELL` are not exported; these are their values in 3.12's and
# 3.13's `Include/internal/pycore_symtable.h`.
FLAGS = [
    (0x004, "parameter"),
    (0x002, "assigned"),
    (0x080, "imported"),
    (0x010, "referenced"),
    (0x001, "declared_global"),
    (0x008, "nonlocal"),
    (0x100, "annotated"),
    (0x200, "comp_iter"),
    (0x040, "free_class"),
    (0x800, "comp_cell"),
]

FLAG_MASK = (1 << symtable.SCOPE_OFF) - 1


def uses_type_params(tree):
    """Whether the program has a `type` statement or a type parameter list."""
    return any(isinstance(node, ast.TypeAlias) or getattr(node, "type_params", None)
               for node in ast.walk(tree))


def scope_lines(table, depth, out):
    kind = table.get_type()
    kind = kind if isinstance(kind, str) else kind.name.lower()
    out.append("  " * depth + f"{kind} {table.get_name()}")
    for sym in sorted(table.get_symbols(), key=lambda s: s.get_name()):
        raw = sym._Symbol__flags
        scope = SCOPES[(raw >> symtable.SCOPE_OFF) & symtable.SCOPE_MASK]
        flags = [name for bit, name in FLAGS if raw & FLAG_MASK & bit]
        suffix = f" ({', '.join(flags)})" if flags else ""
        out.append("  " * (depth + 1) + f"{sym.get_name()}: {scope}{suffix}")
    for child in table.get_children():
        scope_lines(child, depth + 1, out)


GENERATOR = inspect.CO_GENERATOR | inspect.CO_ASYNC_GENERATOR


def makes_classdict_cell(code):
    """Whether `code` is a class body that makes the implicit `__classdict__` cell, which the
    nested scopes that read `__classdict__` capture: the body stores it as `__classdictcell__`.
    A class body's `co_cellvars` alone isn't enough: a comprehension in the body whose iteration
    variable `__classdict__` a lambda captures puts the name there too."""
    return (not code.co_flags & inspect.CO_NEWLOCALS and "__classdict__" in code.co_cellvars
            and "__classdictcell__" in code.co_names)


def qualnames(code, out, gens, classdicts):
    for const in code.co_consts:
        if hasattr(const, "co_qualname"):
            out.append(const.co_qualname)
            if const.co_flags & GENERATOR and const.co_name != "<genexpr>":
                gens.append(const.co_qualname)
            if makes_classdict_cell(const):
                classdicts.append(const.co_qualname)
            qualnames(const, out, gens, classdicts)


def describe(path):
    # ast.parse, symtable and compile decode the bytes by their byte order mark or coding line, as
    # the translator's reader does.
    source = path.read_bytes()
    try:
        tree = ast.parse(source, str(path))
    except SyntaxError as err:
        version = ".".join(map(str, sys.version_info[:2]))
        sys.exit(f"{path}: not valid Python {version}: {err.msg} (line {err.lineno})")
    if uses_type_params(tree):
        return "skip\n"
    try:
        table = symtable.symtable(source, path.name, "exec")
    except SyntaxError as err:
        return f"error: {err.msg} (line {err.lineno})\n"
    out = []
    scope_lines(table, 0, out)
    try:
        code = compile(source, path.name, "exec")
    except SyntaxError as err:
        # An error the compiler reports after the symbol table, such as a repeated keyword.
        return f"error: {err.msg} (line {err.lineno})\n"
    names = []
    gens = []
    classdicts = []
    qualnames(code, names, gens, classdicts)
    out.append("qualnames: " + ", ".join(sorted(names)))
    if gens:
        out.append("generators: " + ", ".join(sorted(gens)))
    if classdicts:
        out.append("classdict cells: " + ", ".join(sorted(classdicts)))
    return "\n".join(out) + "\n"


def main():
    if sys.version_info[:2] not in [(3, 12), (3, 13)]:
        sys.exit("run this script with CPython 3.12 or 3.13; see the module docstring")
    if len(sys.argv) > 2:
        sys.exit(f"usage: {sys.argv[0]} [DIR]")
    test_dir = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).parent / "dyn_tests"
    for path in sorted(test_dir.glob("*.py")):
        path.with_suffix(".symtable").write_text(describe(path))


if __name__ == "__main__":
    main()
