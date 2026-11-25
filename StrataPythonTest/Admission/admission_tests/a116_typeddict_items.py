# Required and NotRequired at the top of a TypedDict's item, also as Annotated's first argument.
from typing import Annotated, NotRequired, Required, TypedDict


class T(TypedDict, total=False):
    a: Required[int]
    b: NotRequired[str]
    c: Annotated[Required[int], "m"]
    d: Required[Annotated[int, "m"]]


def f(t: T) -> int:
    return t["a"]
