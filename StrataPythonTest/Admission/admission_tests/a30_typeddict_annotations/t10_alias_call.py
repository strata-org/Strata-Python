from typing import TypedDict


class M(TypedDict):
    a: int


def get():
    return M


T = get()
x: T = {"a": 1}
x["b"] = 2
