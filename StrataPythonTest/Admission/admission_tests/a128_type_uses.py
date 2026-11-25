# int, float, bool and object as types are admitted: in annotations, as the second argument of
# isinstance, also in nested tuple displays, as a base, as an operand of == or !=, in a type alias's
# value, and bound once to a name that only such uses read.
from typing import List, Tuple

Num = int
Pair = Tuple[int, float]


class K(object):
    pass


def f(x: int, ys: List[float]) -> bool:
    return (isinstance(x, (int, bool)) and isinstance(x, (float, (int, bool))) and type(x) == int
            and type(ys) != float and isinstance(x, Num))


p: Pair = (1, 2.0)
print(f(1, [2.0]), p, K())
