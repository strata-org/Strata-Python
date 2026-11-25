# Forms close to the restrictions' rejections, which stay admitted: a property with its setter,
# a frozen dataclass with literal arguments, a stub with a return annotation, "is None", a
# generator expression as the sole argument of an eager builtin or of str.join, "..." in an
# annotation and as a class's body, a literal __slots__, a docstring, with, plain unpacking, a
# method and a property with its setter whose names are builtins', an annotation name bound
# before, super().name(...) in a method, and a TypedDict with total=False.
from dataclasses import dataclass
from typing import Tuple, TypedDict

Num = int


class P:
    """A point."""

    __slots__ = ("v",)

    def __init__(self) -> None:
        self.v = 1

    @property
    def size(self) -> int:
        return self.v

    @size.setter
    def size(self, n: int) -> None:
        self.v = n

    def format(self) -> str:
        return "p"

    @property
    def abs(self) -> int:
        return self.v

    @abs.setter
    def abs(self, n: int) -> None:
        self.v = n


@dataclass(frozen=True, order=True)
class Q:
    x: int


class E(Exception):
    ...


class M:
    def __enter__(self) -> "M":
        return self

    def __exit__(self, a, b, c) -> bool:
        return False


class Base:
    def m(self) -> int:
        return 1


class Sub(Base):
    def m(self) -> int:
        return super().m() + 1


def stub(x: int) -> int: ...


def first(t: Tuple[Num, ...]) -> Num:
    return t[0]


xs = [1, 2]
total = list(x for x in xs)
text = ", ".join(str(x) for x in xs)
joined = str.join(", ", (str(x) for x in xs))
a, b = 1, 2
same = a is None
with M() as m:
    pass


class Draft(TypedDict, total=False):
    title: str


d: Draft = {"title": "x"}
