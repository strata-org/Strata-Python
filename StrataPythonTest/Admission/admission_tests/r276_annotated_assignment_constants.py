# The constant value of an annotated assignment must be a value of its annotation read as a spec,
# at any level and also for a field that a method annotates: CPython runs each of these, e.g.
# `x * 2` gives "aa" below, where a later stage that read `x: int` would give an int.
from typing import Annotated, Literal, Optional

IntAlias = int
x: int = "a"
y: IntAlias = "a"
z: "int" = "a"
w: Optional[int] = "a"
c: Literal["red"] = "blue"
an: Annotated[int, "m"] = "a"
u: int | None = "a"


class P:
    def __init__(self) -> None:
        self.n: int = "a"


def g() -> int:
    local: str = 1
    print(local)
    return x * 2


print(g(), P().n, y, z, w, c, an, u)
