# Outside Literal, a subscript admits no constant but None and ..., and a string only if it is a
# dotted name.
from typing import Annotated, List


def f(a: Annotated[int, 3], b: List["not a name"]) -> None:
    pass
