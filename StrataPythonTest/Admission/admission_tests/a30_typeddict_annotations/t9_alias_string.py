from typing import TypedDict


class M(TypedDict):
    a: int


T = M
x: "T" = {"a": 1}
x["b"] = 2
