# x annotated StopIteration: x.value holds the exception's value, e.g. slice(1, "a") in
# StopIteration(slice(1, "a")), whose x.value.stop + 1 raises TypeError in CPython. The trusted
# assumption about outside code excludes a value of a builtin class that the table lacks, also
# inside an exception.
def f(x: StopIteration) -> int:
    return x.value.stop + 1
