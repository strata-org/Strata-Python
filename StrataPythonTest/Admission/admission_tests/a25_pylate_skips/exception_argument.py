# A ValueError keeps no arguments in PyLate v0, so its str doesn't run their __repr__.
class S:
    def __init__(self, d: dict) -> None:
        self.d = d

    def __repr__(self) -> str:
        self.d["z"] = 1
        return "s"


def run(d: dict) -> int:
    t = str(S({}))
    for q in d:
        u = str(ValueError(S(d)))
    return 0


r = run({"a": 1})
