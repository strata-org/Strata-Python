# A stub returns X, and a subclass of X, in one world of its base, has a field without an
# annotation: the stub's type is open.
class X:
    def __init__(self) -> None:
        self.a: int = 1


class Y:
    def __init__(self) -> None:
        self.a: int = 1


def pick() -> bool:
    return len("ab") > 1


B = X if pick() else Y


class C(B):
    def __init__(self) -> None:
        self.a: int = 2
        self.b = object()


def get() -> X: ...
