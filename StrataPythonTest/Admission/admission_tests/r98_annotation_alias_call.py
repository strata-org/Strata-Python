# An annotation whose alias is the result of a call, e.g. a TypedDict class that a function
# returns: no type expression.
from typing import TypedDict


class M(TypedDict):
    a: int


def get():
    return M


T = get()
x: T = {"a": 1}
x["b"] = 2
