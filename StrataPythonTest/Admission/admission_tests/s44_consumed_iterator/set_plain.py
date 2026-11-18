# set(R()) has the elements that R's __next__ gives, here str, so hashing them runs no code of an
# unknown value, and no unchecked reason comes from PyLate v0's run.
class R:
    def __init__(self) -> None:
        self.i = 0

    def __iter__(self) -> "R":
        return self

    def __next__(self) -> str:
        if self.i == 1:
            raise StopIteration
        self.i = 1
        return "r"


def main(d) -> int:
    n = 0
    for k in d:
        ys = set(R())
        n = n + 1
    return n


print(main({"a": 1, "b": 2}))
