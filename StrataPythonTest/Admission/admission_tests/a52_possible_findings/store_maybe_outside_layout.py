# o may be a P, whose layout has q: the store outside A's layout is only possible, so the
# program isn't rejected.
class A:
    def __init__(self, x: int) -> None:
        self.x = x


class P:
    def __init__(self) -> None:
        self.q = 0


def pick(flag: bool) -> A | P:
    if flag:
        return A(1)
    return P()


o = pick(len([1]) > 5)
o.q = 1
