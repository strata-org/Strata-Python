# list.remove compares each element with a value of unknown type, whose __eq__ may change the dict.
from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class P:
    x: Any


def f(x: Any, e: dict[Any, int], s: set[Any], d: dict[str, int]) -> int:
    n = 0
    for k in d:
        z = [1, 2]
        z.remove(x)
        n = n + 1
    return n
