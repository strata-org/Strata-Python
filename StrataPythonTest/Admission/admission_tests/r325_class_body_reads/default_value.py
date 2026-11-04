# The default d=value is dataclasses.dataclass, which m applies (hashing).
from dataclasses import dataclass as value


class K:
    pass


class C:
    def m(self, d=value) -> None:
        d(K, eq=True, unsafe_hash=True)

    def value(self) -> int:
        return 7


C().m()
s = {K(), K()}
print(len(s))
