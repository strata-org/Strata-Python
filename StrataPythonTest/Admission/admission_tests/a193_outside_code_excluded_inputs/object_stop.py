# Outside code may pass x a builtin value that has stop as an attribute of its own, e.g.
# e = ValueError() with e.stop = 1, or a slice that the table of types lacks, e.g. slice(1, "a"),
# whose x.stop + 1 raises TypeError in CPython. The trusted assumption about outside code
# (docs/PythonToDyn.md §6.10, Outside code) excludes both, so the test only pins the verdict.
def f(x: object) -> int:
    return x.stop + 1
