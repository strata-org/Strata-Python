# A dataclass whose slots and weakref_slot arguments are False.
from dataclasses import dataclass


@dataclass(frozen=True, slots=False, weakref_slot=False)
class P:
    x: int


print(P(1).x + 1)
