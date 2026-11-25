# A dataclass with slots=True, which returns a new class, or with weakref_slot=True, which needs
# slots=True.
from dataclasses import dataclass


@dataclass(frozen=True, slots=True)
class P:
    x: int


@dataclass(frozen=True, weakref_slot=True)
class Q:
    x: int
