# Attributes that setattr stores in the methods of classes that stubs return: their types are
# open.
class K:
    def __init__(self) -> None:
        self.a: int = 1
        setattr(self, "b", object())


class L:
    def __init__(self, n: str) -> None:
        self.a: int = 1
        setattr(self, n, 2)


def get() -> K: ...


def other() -> L: ...
