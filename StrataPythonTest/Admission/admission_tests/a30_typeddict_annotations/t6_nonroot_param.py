from typing import TypedDict


class M(TypedDict):
    a: int


def f(m: M, x):
    m["b"] = 2


f({"a": 1}, 1)
