# list(R()) is ["r"] in CPython, so the comprehension runs its filter, d.pop("b", 0), while the
# loop iterates d. PyLate v0 must not find the list empty.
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
        ys = [w for w in list(R()) if d.pop("b", 0)]
        n = n + 1
    return n


print(main({"a": 1, "b": 2}))
