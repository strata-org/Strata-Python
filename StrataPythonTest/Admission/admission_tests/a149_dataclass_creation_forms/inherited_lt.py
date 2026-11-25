# order=True with a base's __lt__: @dataclass sets the class's own __lt__ over it.
from dataclasses import dataclass


class P:
    def __lt__(self, other: "P") -> bool:
        return True


@dataclass(frozen=True, order=True)
class A(P):
    x: int


print(A(1) < A(0))
