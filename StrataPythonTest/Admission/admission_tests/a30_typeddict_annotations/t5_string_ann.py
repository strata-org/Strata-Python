from typing import TypedDict


class M(TypedDict):
    a: int


m: "M" = {"a": 1}
m["b"] = 2
