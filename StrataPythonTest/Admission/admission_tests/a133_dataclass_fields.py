# The annotated fields of a dataclass, inherited ones included, are names that its instances have,
# also without a default: hasattr(o, "x") is admitted.
from dataclasses import dataclass


@dataclass(frozen=True)
class P:
    x: int


@dataclass(frozen=True)
class Q(P):
    y: int


def get(o) -> int:
    return o.x if hasattr(o, "x") else 0


print(get(P(3)), get(Q(1, 2)))
