# A range index of unknown type may be an object whose __index__ changes the dict.
from typing import Any


def f(x: Any, xs: list[int], d: dict[str, int]) -> int:
    n = 0
    for k in d:
        y = range(3)[x]
        n = n + 1
    return n
