# Forms that are no type expressions, although CPython 3.12 evaluates most of them: a tuple, a list
# or ... as an argument, Literal[()], Required outside a TypedDict's item, and a subscript of a
# class that declares no type parameters.
from typing import Dict, List, Literal, Optional, Required, Tuple, TypedDict


class K(list):
    pass


class T(TypedDict):
    a: List[Required[int]]


def f(a: List[(int, str),], b: dict[(str, int), int], c: List[[int]], d: tuple[...],
      e: Tuple[..., int], g: tuple[int, ..., int], h: Optional[...], i: Dict[str, [int]],
      j: Literal[()], k: Required[int], m: K[int]) -> int:
    return 0


def ok(a: tuple[int, ...], b: Tuple[int, ...]) -> int:
    return 0
