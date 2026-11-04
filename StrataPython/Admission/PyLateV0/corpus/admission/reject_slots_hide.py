"""`slots-hide-attribute`: a `__slots__` entry may not hide an attribute of a later class.

A `__slots__` entry puts a descriptor in its class, before the attribute of that name that a
later class of the MRO has. CPython reads the slot, which raises `AttributeError` until something
sets it, so `B().get()` raises here, where the analysis would call `A.get`.
"""


class A:
    def get(self) -> int:
        return 1


class B(A):
    __slots__ = ("get",)


def run() -> int:
    try:
        return B().get()
    except AttributeError:
        return 0


r = run()
