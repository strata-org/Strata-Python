# range.count compares each element with a value of unknown type, whose __eq__ may change the dict.
from typing import Any


def f(x: Any, xs: list[int], d: dict[str, int]) -> int:
    n = 0
    for k in d:
        y = range(3).count(x)
        n = n + 1
    return n
