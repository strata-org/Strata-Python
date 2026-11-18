# % formatting of a list in a tuple runs the __repr__ of its elements, which PyLate v0 doesn't follow.
class S:
    def __init__(self, d: dict) -> None:
        self.d = d

    def __repr__(self) -> str:
        self.d["z"] = 1
        return "s"


def run(d: dict) -> int:
    t = str(S({}))
    for q in d:
        u = "%s" % ([S(d)],)
    return 0


r = run({"a": 1})
