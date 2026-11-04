# As shadowed.py, with the method named other.
from dataclasses import dataclass as value


class K:
    a: int

    def __init__(self, a: int) -> None:
        self.a = a


class C:
    def m(self, d=value(K, eq=True, unsafe_hash=True)) -> None:
        pass

    def other(self) -> int:
        return 7


k = K(1)
s = {k}
k.a = 2
print(K(1) == K(1), k in s)
