# A keyword-only default, read in the class body before C binds value.
from dataclasses import dataclass as value


class K:
    pass


class C:
    def m(self, *, d=value(K, eq=True, unsafe_hash=True)) -> None:
        pass

    def value(self) -> int:
        return 7


print(len({K(), K()}))
