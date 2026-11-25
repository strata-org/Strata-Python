# order=True with the class's own __lt__ or __ge__: @dataclass raises TypeError.
from dataclasses import dataclass


@dataclass(frozen=True, order=True)
class A:
    x: int

    def __lt__(self, other: "A") -> bool:
        return True


@dataclass(frozen=True, order=True)
class B:
    x: int

    def __ge__(self, other: "B") -> bool:
        return True


print(A(1) < A(2), B(1) >= B(2))
