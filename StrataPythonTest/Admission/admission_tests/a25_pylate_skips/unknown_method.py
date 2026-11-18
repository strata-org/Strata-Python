# A method of a value of unknown type may run any code: the rules are unchecked.
class M:
    def __init__(self, d: dict) -> None:
        self.d = d

    def poke(self) -> int:
        self.d["z"] = 1
        return 0


def run(d: dict) -> int:
    other = M({})
    other.poke()
    e = ValueError(M(d))
    for k in d:
        e.args[0].poke()
    return 0


r = run({"a": 1})
