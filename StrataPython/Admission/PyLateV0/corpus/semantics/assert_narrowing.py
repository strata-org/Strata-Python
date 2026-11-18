# After "assert x is not None", x is a K, so the read x.v can't raise AttributeError. PyLate v0
# assumes a run without python -O, where a false condition raises.
class K:
    def __init__(self) -> None:
        self.v = 1


def f(x: K | None) -> int:
    assert x is not None
    return x.v


r = f(K())
