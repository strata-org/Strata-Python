# A constant value of a str key of a dict display that an annotated assignment gives a TypedDict
# of the program must be a value of the item of that name, also of an item that a base declares,
# and so must a constant that a call of the class gets as a keyword argument or in a dict display.
from typing import NotRequired, TypedDict


class A(TypedDict):
    x: NotRequired[int]


class B(A):
    y: str


def g(d: B) -> int:
    return d["x"] * 2


t: B = {"x": "a", "y": "s"}
u: "B" = {"x": 1, "y": 2}
print(g(t), u, B(x="a", y="s"), B({"x": 1, "y": 3}))
