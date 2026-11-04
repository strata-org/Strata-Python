# A class decorator may replace the class with any object, here dict or a function. So a base
# that names a decorated class is one that the pass can't resolve, and a write through it is left
# to the analysis-based rule first-write-after-init. A dataclass stays a class.
from dataclasses import dataclass


def deco(c: object) -> object:
    return dict


def to_function(c: object) -> object:
    def f() -> None:
        pass
    return f


@deco
class C:
    pass


@dataclass
class P:
    x: int


@to_function
class R:
    x = 0


class D(C):
    def __getitem__(self, k: object) -> int:
        return 1


class Q(P):
    pass


R.x = 1
R.y = 1
P.y = 1
