# A __hash__ computed from fields in a class without frozen=True disagrees with equality once a
# field changes: rejected by design (EQHS-1). In a frozen dataclass, a user __hash__ isn't modelled
# yet.
from dataclasses import dataclass


class P:
    def __init__(self, x: int) -> None:
        self.x = x

    def __hash__(self) -> int:
        return self.x


class Q:
    def __init__(self, x: int) -> None:
        self.x = x

    __hash__ = lambda self: self.x


@dataclass(frozen=True)
class R:
    x: int

    def __hash__(self) -> int:
        return self.x
