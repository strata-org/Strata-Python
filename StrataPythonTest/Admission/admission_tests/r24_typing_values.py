# A typing member used as a value runs typing's own code, which isn't modelled yet. An alias or a
# base is admitted only if it passes the annotation rule, and an alias used as a value is
# rejected too.
import typing
from typing import Any, List, Optional, Union

Vec = List[float]
Opt = List[float] | None
Mixed = List[isinstance([], List) or int]


class C(Any):
    pass


class L(List[isinstance([], List) or int]):
    pass


def shadow(List: object) -> bool:
    return isinstance([], List)


a = isinstance([], List)
b = isinstance(1, Union[int, str])
print(Vec)
d = isinstance([], typing.List)
e = isinstance(None, Opt)
