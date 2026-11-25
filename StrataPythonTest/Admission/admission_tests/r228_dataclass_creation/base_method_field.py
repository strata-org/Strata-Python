# A field whose name a base's method binds: @dataclass takes the method P.x as the field's
# default, so B() works, and creating C raises TypeError: its field y has no default but follows
# x, which has one.
from dataclasses import dataclass


class P:
    def x(self) -> int:
        return 1


@dataclass(frozen=True)
class B(P):
    x: int


@dataclass(frozen=True)
class C(P):
    x: int
    y: int


b = B()
