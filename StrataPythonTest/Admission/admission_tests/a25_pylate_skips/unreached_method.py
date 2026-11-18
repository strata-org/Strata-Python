# PyLate v0 analyses only what the module runs, so it checks nothing in a method that nobody
# calls.
class C:
    def __init__(self) -> None:
        self.n = 0

    def later(self, d: dict) -> None:
        for q in d:
            d["z"] = 1


c = C()
