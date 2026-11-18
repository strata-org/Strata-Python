# list(v), tuple(v), xs.extend(v) and "".join(v) ask for a length after getting the iterator,
# in CPython 3.12's order: __iter__, then __len__, then __next__.
class Src:
    def __init__(self, k: int) -> None:
        self.v = None
        self.k = k

    def __iter__(self) -> "Src":
        if self.k > 0:
            raise ValueError("no iterator")
        return self

    def __next__(self) -> int:
        raise StopIteration

    def __len__(self) -> int:
        self.v = "s"
        return 0


def main(k) -> str:
    o = Src(k)
    try:
        xs = list(o)
    except ValueError:
        w = o.v
        return str(w)
    return "listed"


print(main(0))
print(main(1))
