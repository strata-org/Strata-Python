# An operation on a value of unknown type runs that value's own methods in CPython, e.g. its
# __eq__, __hash__ or __iter__, which may change the dict that the loop iterates.
from typing import Any


def f(xs: list[Any], d: dict[str, int]) -> int:
    n = 0
    for k in d:
        e: dict[Any, int] = {}
        e[xs[0]] = 1
        n = n + 1
    return n
