# str of a KeyError runs the __repr__ of the missing key, which PyLate v0 doesn't follow.
class S:
    def __init__(self, d: dict) -> None:
        self.d = d

    def __repr__(self) -> str:
        self.d["z"] = 1
        return "s"


def run(d: dict) -> int:
    t = str(S({}))
    m = {}
    for q in d:
        try:
            v = m[S(d)]
        except KeyError as e:
            u = str(e)
    return 0


r = run({"a": 1})
