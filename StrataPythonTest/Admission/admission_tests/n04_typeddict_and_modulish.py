# TypedDict is modelled only as a class base. On an ordinary object, an attribute named like a
# module or a sys member is an ordinary attribute, which isn't modelled yet, written either way.
import typing
from typing import TypedDict

names = ["a"]
M = typing.TypedDict("M", {n: int for n in names})
TD = TypedDict
N = TD("N", {n: int for n in names})


class C:
    pass


c = C()
m = c.modules
c.inspect = 1
setattr(c, "inspect", 1)
