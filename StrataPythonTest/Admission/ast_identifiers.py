"""Print every identifier of a Python file, one per line, sorted; then a line `--`; then each
AST field that held one, as `Class.field`, sorted and once.

An identifier is a str value of any field of any node of CPython's AST, or a str element of a
list field, other than a constant's value and kind, a type comment and a type-ignore tag. A dotted
name (an import's module or alias) gives one line per segment.
`StrataPythonTestExtra/AdmissionWalkTest.lean` compares this with `AstWalk.identifiers`.
"""
import ast
import sys

# Fields whose str values are not identifiers.
SKIPPED = {("Constant", "value"), ("Constant", "kind"), ("TypeIgnore", "tag")}

# The file's bytes, so that a byte order mark or a coding line decides the encoding, as for
# CPython.
with open(sys.argv[1], "rb") as f:
    tree = ast.parse(f.read())
lines = []
fields = set()
for node in ast.walk(tree):
    for field, value in ast.iter_fields(node):
        if field == "type_comment" or (type(node).__name__, field) in SKIPPED:
            continue
        values = value if isinstance(value, list) else [value]
        for v in values:
            if isinstance(v, str):
                lines.extend(v.split("."))
                fields.add(f"{type(node).__name__}.{field}")
print("\n".join(sorted(lines) + ["--"] + sorted(fields)))
