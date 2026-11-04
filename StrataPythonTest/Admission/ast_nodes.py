"""Print every statement and expression node of a Python file, one per line, sorted.

Each line is the node's class name, and for a `Name` also its identifier.
`StrataPythonTestExtra/AdmissionWalkTest.lean` compares this with the admission pass's walk.
"""
import ast
import sys

# The file's bytes, so that a byte order mark or a coding line decides the encoding, as for
# CPython.
with open(sys.argv[1], "rb") as f:
    tree = ast.parse(f.read())
lines = []
for node in ast.walk(tree):
    if isinstance(node, ast.Name):
        lines.append(f"Name {node.id}")
    elif isinstance(node, (ast.stmt, ast.expr)):
        lines.append(type(node).__name__)
print("\n".join(sorted(lines)))
