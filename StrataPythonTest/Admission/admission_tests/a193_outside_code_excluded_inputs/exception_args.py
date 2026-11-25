# x annotated Exception: its args may hold a value of a builtin class that the table of types
# lacks, e.g. Exception(slice(1, 2)). The trusted assumption about outside code excludes it: every
# value that a value of outside code holds is again a value that the trust admits.
def f(x: Exception) -> int:
    return x.args[0] + 1
