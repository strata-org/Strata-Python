# set.discard compares the element with each stored element of equal hash, by the stored element's own __eq__ too, which may change the dict.
from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class P:
    x: Any


def f(x: Any, e: dict[Any, int], s: set[Any], d: dict[str, int]) -> int:
    n = 0
    for k in d:
        s.discard(1)
        n = n + 1
    return n
