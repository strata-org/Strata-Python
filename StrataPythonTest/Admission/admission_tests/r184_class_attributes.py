# A read K.n of a program class K must name a binding of a class of K's MRO (unmodelled-member): x,
# which only K's instances get, and s, which only __slots__ declares, aren't; K.mro is rejected. A
# program function has no attribute that the rules admit, e.g. f.x.
class K:
    __slots__ = ("s",)

    def __init__(self) -> None:
        self.s = 1


class J:
    def __init__(self) -> None:
        self.x = 1


def f() -> int:
    return 1


print(J.x, K.s, K.mro(), f.x)
