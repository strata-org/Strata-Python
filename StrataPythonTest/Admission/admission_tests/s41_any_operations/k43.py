# An operation on a value of unknown type runs that value's own methods in CPython, e.g. its
# __eq__, __hash__ or __iter__, which may change the dict that the loop iterates.
from typing import Any


def f(x: Any) -> int:
    n = 0
    for v in x:
        n = n + 1
    for w in x:
        n = n + 1
    return n
