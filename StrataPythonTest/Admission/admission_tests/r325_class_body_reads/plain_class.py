# As default_call.py, with K a plain class.
from dataclasses import dataclass as value


class K:
    pass


class C:
    def m(self, d=value(K, eq=True, unsafe_hash=True)) -> None:
        pass

    def value(self) -> int:
        return 7


s = {K(), K()}
print(len(s))
