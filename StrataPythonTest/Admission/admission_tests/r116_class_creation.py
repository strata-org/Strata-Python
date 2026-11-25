# Class statements that CPython 3.12 fails to create, in some world of their bases.
from typing import Dict, List, TypedDict


class A:
    __slots__ = ("x",)


class B:
    __slots__ = ("y",)


class P:
    pass


class Q(P):
    pass


class Dup(P, P):
    pass


class Order(P, Q):
    pass


class Layout(A, B):
    pass


class Exc(StopIteration, SystemExit):
    pass


class Exc2(AttributeError, NameError):
    pass


class SlotsExc(A, Exception):
    pass


class SA(StopIteration):
    pass


class SB(SystemExit):
    pass


class SC(SA, SB):
    pass


class TD(TypedDict, P):
    x: int


class TE(TypedDict, Exception):
    x: int


class BadSlot:
    __slots__ = ("a-b",)


class SlotMethod:
    __slots__ = ("x",)

    def x(self) -> int:
        return 1


class SlotMangled:
    __slots__ = ("__x",)

    def _SlotMangled__x(self) -> int:
        return 1


class SlotSelf:
    __slots__ = ("__slots__",)


class IntBase(P, int):
    pass


class IntOrder(P, IntBase):
    pass


class ListBase(P, list):
    pass


class ListDup(ListBase, ListBase):
    pass


class DictBase(dict):
    pass


class DictOrder(Dict[str, int], DictBase):
    pass


class ListOrder(List[int], ListBase):
    pass


flag = len("ab") == 2


class World(P, Q if flag else A):
    pass
