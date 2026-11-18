# Hashing an instance of a frozen dataclass hashes its fields: a field of unknown type hashes by its own __hash__, which may change the dict.
from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class P:
    x: Any


def f(x: Any, e: dict[Any, int], s: set[Any], d: dict[str, int]) -> int:
    n = 0
    for k in d:
        y = {P(x): 1}
        n = n + 1
    return n
