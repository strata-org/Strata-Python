# As attr_dataclass.py, with a name that CPython reads as written: the call is rejected (hashing,
# class-decorator).
import attr_lib_plain


class K:
    a: int

    def __init__(self, a: int) -> None:
        self.a = a


class C:
    def m(self, d=attr_lib_plain.dc(K, eq=True, unsafe_hash=True)) -> None:
        pass


k = K(1)
s = {k}
k.a = 2
print(K(1) == K(1), k in s)
