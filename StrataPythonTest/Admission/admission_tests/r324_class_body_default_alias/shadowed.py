# A read in a class body may get the module's binding: CPython 3.12 reads a class body's names in
# the class's namespace, then in the module's. The default runs dataclasses.dataclass(K, eq=True,
# unsafe_hash=True) before C binds value, so K's hash disagrees with its equality: CPython prints
# True False. The pass rejects the call, as in control.py, where the method has another name.
from dataclasses import dataclass as value


class K:
    a: int

    def __init__(self, a: int) -> None:
        self.a = a


class C:
    def m(self, d=value(K, eq=True, unsafe_hash=True)) -> None:
        pass

    def value(self) -> int:
        return 7


k = K(1)
s = {k}
k.a = 2
print(K(1) == K(1), k in s)
