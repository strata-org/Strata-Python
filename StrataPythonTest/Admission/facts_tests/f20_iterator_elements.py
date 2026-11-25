# The elements of a program iterator's results are what its __next__ gave: each call gives its own
# object, so the write through xs[0] may not reach xs[1], and the fact for xs[1].v is bool or int,
# never bool alone; and set.union takes the str that RS gives, as well as the list's int.
class Box:
    def __init__(self, v: int) -> None:
        self.v: int | bool = v


class R:
    def __init__(self) -> None:
        self.i = 0

    def __iter__(self) -> "R":
        return self

    def __next__(self) -> Box:
        if self.i == 2:
            raise StopIteration
        self.i = self.i + 1
        return Box(self.i)


class RS:
    def __init__(self) -> None:
        self.i = 0

    def __iter__(self) -> "RS":
        return self

    def __next__(self) -> str:
        if self.i == 1:
            raise StopIteration
        self.i = 1
        return "r"


def main() -> None:
    xs = list(R())
    xs[0].v = True
    w = xs[1].v
    print(w)
    s: set[int] = set()
    u = s.union(RS(), [3])
    for e in u:
        print(e * 2)


main()
