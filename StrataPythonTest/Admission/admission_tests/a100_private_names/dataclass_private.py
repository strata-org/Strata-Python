# A frozen dataclass with a private field, which the class renames.
from dataclasses import dataclass


@dataclass(frozen=True)
class P:
    __x: int


print(P(1))
