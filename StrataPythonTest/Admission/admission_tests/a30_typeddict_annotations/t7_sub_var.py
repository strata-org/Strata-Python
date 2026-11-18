from typing import TypedDict


class M(TypedDict):
    a: int


class N(M):
    c: int


n: N = {"a": 1, "c": 2}
n["b"] = 2
