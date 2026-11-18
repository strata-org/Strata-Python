# list(R()) has the elements that R's __next__ gives, here "r", which R doesn't hold, so PyLate v0
# gives the list elements of unknown type: v[0] may be anything, and code that uses it runs.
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
    v = list(R())
    w = v[0]
    for k in d:
        d[w] = 1
    return 0


print(main({"a": 1}))
