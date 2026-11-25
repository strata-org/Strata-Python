# In class C, CPython reads attr_lib.__dc as attr_lib._C__dc, the import of dataclass, which makes
# K's hash disagree with its equality: CPython prints True False. The pass rejects the attribute.
import attr_lib


class K:
    a: int

    def __init__(self, a: int) -> None:
        self.a = a


class C:
    def m(self, d=attr_lib.__dc(K, eq=True, unsafe_hash=True)) -> None:
        pass


k = K(1)
s = {k}
k.a = 2
print(K(1) == K(1), k in s)
