# Constants that are values of their annotations read as specs: with the promotions of PEP 484,
# through aliases, also a chain of 20 aliases that each read the one below twice, and in a
# NotRequired item of a TypedDict's base. A value that isn't a constant isn't checked, and neither
# is a dict display for an annotation that isn't the TypedDict itself, e.g. Optional[B]: a later
# stage must check those annotations, not assume them.
from typing import Annotated, NotRequired, Optional, TypedDict, Union

B0 = int
B1 = Union[B0, B0]
B2 = Union[B1, B1]
B3 = Union[B2, B2]
B4 = Union[B3, B3]
B5 = Union[B4, B4]
B6 = Union[B5, B5]
B7 = Union[B6, B6]
B8 = Union[B7, B7]
B9 = Union[B8, B8]
B10 = Union[B9, B9]
B11 = Union[B10, B10]
B12 = Union[B11, B11]
B13 = Union[B12, B12]
B14 = Union[B13, B13]
B15 = Union[B14, B14]
B16 = Union[B15, B15]
B17 = Union[B16, B16]
B18 = Union[B17, B17]
B19 = Union[B18, B18]
B20 = Union[B19, B19]


class A(TypedDict):
    x: NotRequired[int]


class B(A):
    y: str


f: float = 1
n: Optional[int] = None
k: B20 = 0
t: B = {"x": 1, "y": "s"}
o: Optional[B] = {"x": "a", "y": "s"}
s: int = len("ab")
an: Annotated[int, "m"] = 1
u: int | None = None


def g(z: B20 = 0) -> None:
    v: "float" = True
    print(z, v, B(x=2, y="s"))


g()
print(f, n, k, t, o, s, an, u)
