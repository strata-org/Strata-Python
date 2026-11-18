# A dict comprehension over a user iterator runs __next__, which PyLate v0 doesn't follow.
class It:
    def __init__(self, d: dict) -> None:
        self.d = d
        self.n = 0

    def __iter__(self) -> "It":
        return self

    def __next__(self) -> int:
        self.d["z"] = 1
        if self.n > 0:
            raise StopIteration
        self.n = self.n + 1
        return 1


def run(d: dict) -> int:
    first = next(It({}))
    for q in d:
        u = {x: 1 for x in It(d)}
    return 0


r = run({"a": 1})
