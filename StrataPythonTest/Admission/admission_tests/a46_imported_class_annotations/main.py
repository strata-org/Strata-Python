# An annotation may join a class of another program module with None, through "from ... import"
# or through the module: CPython 3.12 evaluates each of these.
from typing import Optional
from shapes import Point
import shapes


def joined(p: Point | None) -> int:
    return 1


def optional(p: Optional[Point]) -> int:
    return 1


def through_module(p: shapes.Point | None) -> int:
    return 1
