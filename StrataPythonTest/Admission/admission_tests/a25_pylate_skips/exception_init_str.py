# An exception keeps its arguments even when its __init__ doesn't pass them on, so its str runs
# their __str__, which PyLate v0 doesn't follow.
class S:
    def __init__(self, d: dict) -> None:
        self.d = d

    def __str__(self) -> str:
        self.d["z"] = 1
        return "s"


class E(Exception):
    def __init__(self, s: S) -> None:
        self.s = s


def run(d: dict) -> int:
    t = str(S({}))
    e = E(S(d))
    for q in d:
        u = str(e)
    return 0


r = run({"a": 1})
