#!/usr/bin/env python3
"""Print every annotated assignment of a Python program, with its annotation's text.

For `FILE`, prints one JSON object per `x: T` statement, anywhere in the program:
`{"kind": K, "line": L, "col": C, "name": N, "class": S, "text": T}`.  `T` is `ast.unparse` of the
annotation, with its private names mangled as CPython's compiler mangles them in the innermost
enclosing class: names, attribute names and a lambda's parameter names, but not keyword argument
names.  `K` is `"decl"` for a statement of a function body, `"field"` for a simple name of a
class body, and `"other"` otherwise; `L` and `C` are the statement's line (from 1) and column
(from 0, in characters, lines split at newlines only, as CPython counts them); `N` is a
field's name, mangled, and `S` the line of its class statement.
`StrataPythonTestExtra/DynTranslateTest.lean` checks each declaration's text against the
statement at its position, and each field's against the class body's, which tests
`Unparse.text` against CPython on the whole corpus.

Run it with CPython 3.12:

    python3.12 StrataPythonTest/Dyn/annotation_text.py FILE
"""

import ast
import copy
import json
import sys


def mangle(cls, name):
    """`name` as the compiler mangles it in the class `cls`, or as it is."""
    if cls is None or not name.startswith("__") or name.endswith("__") or "." in name:
        return name
    stripped = cls.lstrip("_")
    return f"_{stripped}{name}" if stripped else name


class Mangler(ast.NodeTransformer):
    """Mangles the private names of an expression for the class `cls`."""

    def __init__(self, cls):
        self.cls = cls

    def visit_Name(self, node):
        node.id = mangle(self.cls, node.id)
        return node

    def visit_Attribute(self, node):
        self.generic_visit(node)
        node.attr = mangle(self.cls, node.attr)
        return node

    def visit_arg(self, node):
        self.generic_visit(node)
        node.arg = mangle(self.cls, node.arg)
        return node


def walk(node, cls, cls_line, scope, lines, out):
    """Append each annotated assignment under `node` to `out`.  `cls` is the innermost
    enclosing class's name, `cls_line` its class statement's line, `scope` the kind of the
    innermost enclosing scope."""
    if isinstance(node, ast.AnnAssign):
        ann = Mangler(cls).visit(copy.deepcopy(node.annotation))
        line = lines[node.lineno - 1].encode("utf-8")
        col = len(line[: node.col_offset].decode("utf-8"))
        simple = isinstance(node.target, ast.Name) and node.simple
        kind = "decl" if scope == "function" else ("field" if scope == "class" and simple else "other")
        name = mangle(cls, node.target.id) if simple else None
        out.append({"kind": kind, "line": node.lineno, "col": col, "name": name,
                    "class": cls_line if kind == "field" else None, "text": ast.unparse(ann)})
    if isinstance(node, ast.ClassDef):
        for child in node.bases + node.keywords + node.decorator_list:
            walk(child, cls, cls_line, scope, lines, out)
        for child in node.body:
            walk(child, node.name, node.lineno, "class", lines, out)
        return
    if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
        for child in ast.iter_child_nodes(node):
            body = node.body
            inner = child in body if isinstance(body, list) else child is body
            walk(child, cls, cls_line, "function" if inner else scope, lines, out)
        return
    for child in ast.iter_child_nodes(node):
        walk(child, cls, cls_line, scope, lines, out)


def main():
    with open(sys.argv[1], encoding="utf-8") as f:
        source = f.read()
    out = []
    walk(ast.parse(source), None, None, "module", source.split("\n"), out)
    for entry in out:
        print(json.dumps(entry))


if __name__ == "__main__":
    main()
