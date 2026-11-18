# Ordering two tuples runs the __lt__ of their elements, which PyLate v0 doesn't follow.
class L:
    def __init__(self, d: dict) -> None:
        self.d = d

    def __lt__(self, o: "L") -> bool:
        self.d["z"] = 1
        return True


def run(d: dict) -> int:
    c = L({}) < L({})
    a = L(d)
    b = L(d)
    for q in d:
        u = (a,) < (b,)
    return 0


r = run({"a": 1})
