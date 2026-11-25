# In class C's body, CPython reads __dc as _C__dc, the import of dataclass, which makes K's hash
# disagree with its equality: CPython prints True False. The pass rejects the read.
from dataclasses import dataclass as _C__dc


class K:
    a: int

    def __init__(self, a: int) -> None:
        self.a = a


class C:
    def m(self, d=__dc(K, eq=True, unsafe_hash=True)) -> None:
        pass


k = K(1)
s = {k}
k.a = 2
print(K(1) == K(1), k in s)
