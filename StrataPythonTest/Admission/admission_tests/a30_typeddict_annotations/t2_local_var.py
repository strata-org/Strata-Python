from typing import TypedDict


class M(TypedDict):
    a: int


def f() -> None:
    m: M = {"a": 1}
    m["b"] = 2


f()
