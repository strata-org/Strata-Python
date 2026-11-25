# Class decorators other than @dataclass with literal known arguments (CGEN-8), and dataclasses
# that aren't frozen (EQHS-1). @dataclass takes no positional argument and applies once.
from dataclasses import dataclass


def deco(c):
    return c


@deco
class A:
    pass


class B:
    x: int


D = dataclass(frozen=True)(B)
flag = True


@dataclass(frozen=True, eq=flag)
class C:
    x: int


@dataclass(frozen=True, slots=True)
class E:
    x: int


@dataclass(frozen=True, nonsense=True)
class F:
    x: int


@dataclass
class G:
    x: int


@dataclass(order=True)
class H:
    x: int


@dataclass(B)
class P:
    x: int


@dataclass
@dataclass(frozen=True)
class Twice:
    x: int
