# str of an exception runs BaseException.__str__ even when its class defines __repr__, so it runs
# the __str__ of its argument, which PyLate v0 doesn't follow.
class S:
    def __init__(self, d: dict) -> None:
        self.d = d

    def __str__(self) -> str:
        self.d["z"] = 1
        return "s"


class E(Exception):
    def __init__(self, s: S) -> None:
        self.s = s

    def __repr__(self) -> str:
        return "E"


def run(d: dict) -> int:
    t = str(S({}))
    e = E(S(d))
    for q in d:
        u = str(e)
    return 0


r = run({"a": 1})
