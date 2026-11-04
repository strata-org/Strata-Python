# A subclass of a builtin collection may define no name that the collection has, since CPython's
# C code calls some overrides and skips others: str's upper, List[int]'s append, and dict's items
# and __iter__ are rejected. A name that the collection doesn't have, such as total, is admitted.
from typing import List


class S(str):
    def upper(self):
        return "user"


class L(List[int]):
    def append(self, x):
        pass


class D(dict):
    def items(self):
        return []

    def __iter__(self):
        return iter(["a"])


class E(list):
    def total(self):
        return 0
