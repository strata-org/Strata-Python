from typing import TypedDict


class M(TypedDict):
    a: int


def mk() -> M:
    return {"a": 1}


m = mk()
m["b"] = 2
