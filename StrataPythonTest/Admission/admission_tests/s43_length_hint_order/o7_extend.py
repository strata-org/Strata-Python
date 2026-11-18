# list(v), tuple(v), xs.extend(v) and "".join(v) ask for a length after getting the iterator,
# in CPython 3.12's order: __iter__, then __len__, then __next__.
class Src:
    def __init__(self, d: dict[str, int]) -> None:
        self.d = d
        self.armed = None

    def __iter__(self) -> "Src":
        self.armed = 1
        return self

    def __next__(self) -> str:
        raise StopIteration

    def __len__(self) -> int:
        a = self.armed
        if a is not None:
            self.d[str(len(self.d))] = 1
        return 0

    def reset(self) -> None:
        self.armed = None


def main(d) -> int:
    s = Src(d)
    it0 = iter(s)
    y0 = len(s)
    s.reset()
    xs0 = list(s)
    s.reset()
    n = 0
    for k in d:
        ys: list[str] = []
        ys.extend(s)
        s.reset()
        n = n + 1
    return n


print(main({"a": 1}))
