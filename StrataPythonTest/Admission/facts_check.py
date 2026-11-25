"""Check the admission pass's facts about a program against CPython.

Usage: python3 facts_check.py PROGRAM.py FACTS.json

FACTS.json holds `{"tags": [[start, stop, [tag, ...]], ...], "mro": [[class, [name, ...]], ...]}`,
with byte offsets into PROGRAM.py. The program runs with each expression that has tags wrapped
so that it records the tag of every value it produces. The check fails if a recorded tag is not
among the expression's tags, if no expression has the fact's range or CPython never runs it, or if
a class's `__mro__` differs from its fact. It prints nothing and exits 0 when every fact holds.
"""

import ast
import json
import os
import sys
import types


def tag_of(value):
    """PyLate v0's tag for a value: `obj:C` for an instance of a program class C."""
    builtin = {
        bool: "bool", int: "int", float: "float", complex: "complex", str: "str",
        bytes: "bytes", list: "list", dict: "dict", set: "set", tuple: "tuple",
        range: "range", type(None): "none", types.GeneratorType: "gen",
        types.FunctionType: "func", types.BuiltinFunctionType: "func",
        types.MethodType: "func", type: "type", type({}.keys()): "dict_keys",
        type({}.items()): "dict_items", type({}.values()): "dict_values",
        type(NotImplemented): "NotImplemented", types.UnionType: "type_union",
    }
    # PyLate v0 gives the builtin iterators the tag of generators.
    for it in (iter([]), iter(()), iter(set()), iter({}), iter(""), iter(range(0)),
               iter({}.items()), iter({}.values())):
        builtin[type(it)] = "gen"
    t = type(value)
    if t in builtin:
        return builtin[t]
    return f"obj:{t.__name__}"


def main():
    program, facts_file = sys.argv[1], sys.argv[2]
    with open(program, "rb") as handle:
        data = handle.read()
    with open(facts_file) as handle:
        facts = json.load(handle)
    line_starts = [0]
    for i, byte in enumerate(data):
        if byte == ord("\n"):
            line_starts.append(i + 1)
    tree = ast.parse(data)
    wanted = {(start, stop): (k, tags) for k, (start, stop, tags) in enumerate(facts["tags"])}
    found = set()

    class Wrap(ast.NodeTransformer):
        def generic_visit(self, node):
            super().generic_visit(node)
            if not isinstance(node, ast.expr):
                return node
            start = line_starts[node.lineno - 1] + node.col_offset
            stop = line_starts[node.end_lineno - 1] + node.end_col_offset
            if (start, stop) not in wanted or isinstance(getattr(node, "ctx", None), (ast.Store, ast.Del)):
                return node
            k = wanted[(start, stop)][0]
            found.add(k)
            # `(_fact_reached(k), node)[1]` marks the expression as reached before it runs, so an
            # expression that raises still counts as run.
            reached = ast.Call(ast.Name("_fact_reached", ast.Load()), [ast.Constant(k)], [])
            pair = ast.Subscript(ast.Tuple([reached, node], ast.Load()), ast.Constant(1), ast.Load())
            call = ast.Call(ast.Name("_fact_record", ast.Load()), [ast.Constant(k), pair], [])
            return ast.copy_location(call, node)

    tree = ast.fix_missing_locations(Wrap().visit(tree))
    problems = [f"no load expression at bytes {start}-{stop}"
                for k, (start, stop, _) in enumerate(facts["tags"]) if k not in found]
    seen = {}
    reached_set = set()

    def reached(k):
        reached_set.add(k)

    def record(k, value):
        seen.setdefault(k, set()).add(tag_of(value))
        return value

    # The program's other modules sit beside it.
    sys.path.insert(0, os.path.dirname(os.path.abspath(program)))
    namespace = {"__name__": "__main__", "_fact_record": record, "_fact_reached": reached}
    try:
        exec(compile(tree, program, "exec"), namespace)
    except BaseException as error:  # noqa: BLE001 - the facts before the raise still count
        print(f"note: the program raised {type(error).__name__}", file=sys.stderr)
    problems += [f"bytes {start}-{stop}: CPython never ran the expression"
                 for k, (start, stop, _) in enumerate(facts["tags"]) if k in found and k not in reached_set]
    for k, observed in sorted(seen.items()):
        start, stop, tags = facts["tags"][k]
        extra = sorted(observed - set(tags))
        if extra:
            problems.append(f"bytes {start}-{stop}: CPython gives {extra}, the fact says {tags}")
    for name, mro in facts["mro"]:
        actual = [c.__name__ for c in namespace[name].__mro__]
        if actual != mro:
            problems.append(f"class {name}: CPython's MRO is {actual}, the fact says {mro}")
    for problem in problems:
        print(problem)
    sys.exit(1 if problems else 0)


if __name__ == "__main__":
    main()
