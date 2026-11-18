# A KeyError keeps the missing key, so its str runs the key's __repr__, which PyLate v0 doesn't
# follow.
class S:
    def __init__(self, d: dict) -> None:
        self.d = d

    def __repr__(self) -> str:
        self.d["z"] = 1
        return "s"


def run(d: dict) -> int:
    t = str(S({}))
    e = {}
    for q in d:
        try:
            u = e[S(d)]
        except KeyError as k:
            print(k)
    return 0


r = run({"a": 1})
