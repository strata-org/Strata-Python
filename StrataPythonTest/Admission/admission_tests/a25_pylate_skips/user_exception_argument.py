# An exception class without __init__ keeps no arguments in PyLate v0, so its str doesn't run
# their __str__.
class S:
    def __init__(self, d: dict) -> None:
        self.d = d

    def __str__(self) -> str:
        self.d["z"] = 1
        return "s"


class E(Exception):
    pass


def run(d: dict) -> int:
    t = str(S({}))
    for q in d:
        u = str(E(S(d)))
    return 0


r = run({"a": 1})
