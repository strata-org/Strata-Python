# Classes that CPython creates: a TypedDict that extends a TypedDict, exceptions whose instance
# layouts combine, classes whose slots extend their bases' layouts, and typing aliases beside
# their origins.
from typing import Dict, List, TypedDict


class M(TypedDict):
    name: str


class N(M):
    age: int


class E1(OSError, UnicodeError):
    pass


class E2(KeyError, StopIteration):
    pass


class S(StopIteration):
    __slots__ = ("x",)


class T(S, KeyError):
    pass


class P:
    __slots__ = ("__x",)

    def x(self) -> int:
        return 1


class L1(List[int], list):
    pass


class L2(list, List[int]):
    pass


class D1(dict):
    pass


class D2(D1, Dict[str, int]):
    pass
