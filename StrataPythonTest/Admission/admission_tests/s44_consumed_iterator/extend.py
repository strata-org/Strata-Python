# ys.extend(S(d)) calls S.__iter__, which gives R, and then R.__next__, which changes the dict. CPython
# doesn't call R.__iter__, so the call doesn't run Q.__next__, which doesn't change the dict.
class Q:
    def __init__(self, d: dict[str, int], k: int) -> None:
        self.d = d
        self.k = k
        self.i = 0

    def __iter__(self) -> "Q":
        return self

    def __next__(self) -> str:
        if self.i == 1:
            raise StopIteration
        self.i = 1
        return "q"


class R:
    def __init__(self, d: dict[str, int], k: int) -> None:
        self.d = d
        self.k = k
        self.i = 0

    def __iter__(self) -> Q:
        return Q(self.d, self.k)

    def __next__(self) -> str:
        if self.i == 1:
            raise StopIteration
        self.i = 1
        if self.k == 0:
            self.d[str(len(self.d))] = 1
        return "r"


class S:
    def __init__(self, d: dict[str, int]) -> None:
        self.d = d

    def __iter__(self) -> R:
        return R(self.d, 0)


def main(d) -> int:
    r = R({"x": 1}, 1)
    z = next(r)
    q = iter(r)
    w = next(q)
    q2 = iter(Q({"x": 1}, 1))
    n = 0
    for k in d:
        ys: list[str] = []
        ys.extend(S(d))
        n = n + 1
    return n


print(main({"a": 1}))
