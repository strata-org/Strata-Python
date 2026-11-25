# Annotations that read as specs: a class defined after the function that reads it in its body or
# in a string, an alias of a type, builtin and typing forms, Literal and Annotated values, and
# Literal imported under another name. A class body's string may name a class defined after it.
from typing import Annotated, Literal
from typing import Literal as L

Ints = list[int]


def f() -> int:
    x: Later = Later()
    y: Ints = [1]
    z: int = 0
    print(x, y)
    return z


def g(a: Literal["red"], b: Annotated[int, "positive"], c: L["red"], d: "Later") -> None:
    print(a, b, c, d)


class Early:
    nxt: "Later"


class Later:
    def __init__(self) -> None:
        self.n: list[int] = []


class Node:
    nxt: "Later"


print(f())
g("red", 1, "red", Later())
