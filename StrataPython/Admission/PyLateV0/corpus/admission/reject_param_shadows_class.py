"""`use-before-def`: a parameter named like a class hides an indirect call.

`make` calls its parameter `A`, which holds `B`, whose `__init__` calls a later def.
"""
class A:
    pass


class B:
    def __init__(self) -> None:
        later()


def make(A) -> object:
    return A()


cs = [B]
o = make(cs[0])


def later() -> None:
    pass
