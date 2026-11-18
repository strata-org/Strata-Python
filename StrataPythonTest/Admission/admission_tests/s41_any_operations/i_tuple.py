# A tuple index of unknown type may be an object whose __index__ changes the dict.
from typing import Any


def f(x: Any, xs: list[int], d: dict[str, int]) -> int:
    n = 0
    for k in d:
        y = (1, 2)[x]
        n = n + 1
    return n
