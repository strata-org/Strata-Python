"""`slots-hide-attribute`: a `__slots__` entry may not hide a property of a later class.

A `__slots__` entry puts a descriptor in its class, before the property of that name that a later
class of the MRO has. CPython reads the slot, which raises `AttributeError` until something sets
it, so `B().v` raises here and `t` stays `"s"`, where the analysis would call `A.v`.
"""


class A:
    @property
    def v(self) -> int:
        return 1


class B(A):
    __slots__ = ("v",)


def run() -> str:
    t = "s"
    try:
        t = B().v
    except AttributeError:
        return t + t
    return "done"


r = run()
