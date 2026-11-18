# list.sort runs __lt__, which PyLate v0 doesn't follow there: the rules are unchecked.
class L:
    def __init__(self, d: dict, v: int) -> None:
        self.d = d
        self.v = v

    def __lt__(self, o: "L") -> bool:
        self.d["z"] = 1
        return self.v < o.v


def run(d: dict) -> int:
    a = L({}, 1)
    b = L({}, 2)
    c = a < b
    xs = [L(d, 2), L(d, 1)]
    for q in d:
        xs.sort()
    return 0


r = run({"a": 1})
