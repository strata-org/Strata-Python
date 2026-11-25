# A string that spells a name gets the checks of that name: each annotation below is rejected as
# it would be without the quotes.
from typing import List, Optional, Tuple

E = Tuple[()]
F = dict[int]
G = "F"
O = Optional


def f(x: "E") -> int:
    return 0


def g(x: G) -> int:
    return 0


def h(x: List["E"]) -> int:
    return 0


def k(x: List["Optional"], y: List["O"]) -> int:
    return 0


def m() -> int:
    z: "E" = ()
    return len(z)
