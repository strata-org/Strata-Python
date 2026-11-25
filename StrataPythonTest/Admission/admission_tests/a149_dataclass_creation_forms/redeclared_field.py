# A field that a base dataclass declares too: the base declares it without a value, so the class
# has no attribute of its name, and @dataclass gives it no default.
from dataclasses import dataclass


@dataclass(frozen=True)
class P:
    x: int


@dataclass(frozen=True)
class B(P):
    x: int
    y: int


print(B(1, 2))
