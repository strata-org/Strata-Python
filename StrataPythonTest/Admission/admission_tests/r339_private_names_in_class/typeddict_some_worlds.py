# TD is a TypedDict in one world only, as its base Base may be A or B: its private item is
# rejected all the same.
from typing import TypedDict


class A(TypedDict):
    x: int


class B:
    x: int


if len("ab") > 1:
    Base = A
else:
    Base = B


class TD(Base):
    __k: int


t: TD = {"x": 1, "_TD__k": "a"}
print(t)
