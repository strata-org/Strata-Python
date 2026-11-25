# As dataclass_default.py, with one name: the call is rejected (hashing, class-decorator).
from dataclasses import dataclass as dc


class K:
    a: int

    def __init__(self, a: int) -> None:
        self.a = a


class C:
    def m(self, d=dc(K, eq=True, unsafe_hash=True)) -> None:
        pass


k = K(1)
s = {k}
k.a = 2
print(K(1) == K(1), k in s)
