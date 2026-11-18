# str.format runs __format__, which PyLate v0 doesn't follow: the rules are unchecked.
class S:
    def __init__(self, d: dict) -> None:
        self.d = d

    def __str__(self) -> str:
        self.d["z"] = 1
        return "s"


def run(d: dict) -> int:
    t = str(S({}))
    s = S(d)
    for q in d:
        u = "{}".format(s)
    return 0


r = run({"a": 1})
