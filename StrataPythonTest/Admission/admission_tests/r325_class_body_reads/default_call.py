# A read in a class body before the class's own binding gets the module's binding, as CPython
# 3.12 reads a class body's names (the other modules of this test, and r324). The default calls
# dataclasses.dataclass on K before C binds value.
from dataclasses import dataclass as value


class K:
    def __init__(self) -> None:
        pass


class C:
    def m(self, d=value(K, eq=True, unsafe_hash=True)) -> None:
        pass

    def value(self) -> int:
        return 7


s = {K(), K()}
print(len(s))
