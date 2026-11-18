# list.sort calls its key function on each element, which PyLate v0 doesn't follow.
class S:
    def __init__(self, d: dict) -> None:
        self.d = d


def k(s: S) -> int:
    s.d["z"] = 1
    return 1


def run(d: dict) -> int:
    for q in d:
        xs = [S(d)]
        xs.sort(key=k)
    return 0


r = run({"a": 1})
