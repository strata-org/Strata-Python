# "".join(S(d)) calls S.__iter__, which gives R, then R.__iter__, which gives Q, then R.__len__,
# which changes the dict, and then Q.__next__. CPython asks R for its length, not Q.
class Q:
    def __init__(self) -> None:
        self.i = 0

    def __iter__(self) -> "Q":
        return self

    def __next__(self) -> str:
        if self.i == 1:
            raise StopIteration
        self.i = 1
        return "a"


class R:
    def __init__(self, d: dict[str, int], k: int) -> None:
        self.d = d
        self.k = k

    def __iter__(self) -> Q:
        return Q()

    def __next__(self) -> str:
        if self.k > 0:
            return "x"
        raise StopIteration

    def __len__(self) -> int:
        self.d[str(len(self.d))] = 1
        return 0


class S:
    def __init__(self, d: dict[str, int]) -> None:
        self.d = d

    def __iter__(self) -> R:
        return R(self.d, 0)


def main(d) -> int:
    r = R(d, 1)
    m = len(r)
    q = iter(Q())
    z = next(r)
    n = 0
    for k in d:
        y = "".join(S(d))
        n = n + 1
    return n


print(main({"a": 1}))
