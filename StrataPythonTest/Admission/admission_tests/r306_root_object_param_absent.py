# x is annotated object, which admits builtin types that the program's type set lacks, e.g. slice:
# h(slice(1, 2)) returns 1 in CPython. Outside code passes no such value (docs/PythonToDyn.md
# §6.10, Outside code), so x.indices raises AttributeError, but the member rules reject it, as an
# extra rejection.
def h(x: object) -> int:
    return x.indices(3)[0]
