# A typing alias as a base stands for its origin and Generic, whose instance layout is object's:
# CPython 3.12 refuses a nonempty __slots__ on a subclass of Tuple, as on one of tuple, and the
# layouts of List[int] and dict conflict, as those of list and dict do.
from typing import List, Tuple


class F(Tuple):
    __slots__ = ("a",)


class H(List[int], dict):
    pass
