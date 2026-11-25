# A frozen dataclass with slots=False.
from dataclasses import dataclass


@dataclass(frozen=True, slots=False)
class P:
    x: int


n = P(1).x + 1
