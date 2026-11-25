# Forms that CPython 3.12 can't run, or that the rules don't model: stacked decorators
# (@property on a property raises TypeError), a class keyword other than metaclass= (which
# object.__init_subclass__ refuses), a TypedDict's total= other than a literal True or False, and
# a builtin's generic alias used as a value.
from typing import TypedDict


class B:
    pass


class C:
    def __init__(self) -> None:
        self.v = 1

    @property
    @property
    def p(self) -> int:
        return self.v


class K(B, flag=True):
    pass


FLAG = False


class T(TypedDict, total=FLAG):
    a: int


D = dict[str, int]
print(D)
xs = list[int]()
