# Comparing two instances of a dataclass compares their fields: a field of unknown type compares by its own __eq__, which may change the dict.
from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class P:
    x: Any


def f(x: Any, e: dict[Any, int], s: set[Any], d: dict[str, int]) -> int:
    n = 0
    for k in d:
        y = P(x) == P(1)
        n = n + 1
    return n
