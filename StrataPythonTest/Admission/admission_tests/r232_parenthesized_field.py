# A parenthesized annotated target in a class body, `(x): int`, declares no field: CPython 3.12
# records no annotation for it, so a dataclass and a TypedDict have no field x, and P(1) raises
# TypeError.
from dataclasses import dataclass
from typing import TypedDict


@dataclass(frozen=True)
class P:
    (x): int


class T(TypedDict):
    (y): int


class K:
    (z): int


print(P(1))
