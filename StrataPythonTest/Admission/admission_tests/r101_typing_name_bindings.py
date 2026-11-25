# Bindings of names that PyLate v0 reads by their spelling in an annotation, to something other
# than the typing member of that name: PyLate v0 would read x: List as a list after List = None.
from typing import Dict as List

Tuple = str
Optional = None


def f(x: Tuple = "a") -> int:
    y = x + x
    return len(y)


def h(Union: int) -> int:
    return Union
