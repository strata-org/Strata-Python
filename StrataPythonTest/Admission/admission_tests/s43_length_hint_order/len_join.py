# list(v), tuple(v), xs.extend(v) and "".join(v) ask for a length after getting the iterator,
# in CPython 3.12's order: __iter__, then __len__, then __next__.
class Src:
    def __init__(self, d: dict[str, int]) -> None:
        self.d = d
        self.i = 0

    def __len__(self) -> int:
        self.d[str(len(self.d))] = 1
        return 0

    def __iter__(self) -> "Src":
        self.i = 0
        return self

    def __next__(self) -> str:
        if self.i == 1:
            raise StopIteration
        self.i = 1
        return "ab"


def main(d) -> int:
    s = Src(d)
    t = Src(d)
    xs: list[int] = [1, 2]
    n = 0
    y0 = len(s)
    y1 = list(s)
    for k in d:
        y = ''.join(s)
        n = n + 1
    return n


print(main({"a": 1}))
