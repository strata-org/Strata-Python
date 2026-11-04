# Classes that keep their shapes: a property chain, a value write to a key the class body
# binds, a dunder the class defines, and items deleted.
class P:
    x: int = 0

    def __init__(self, v: int) -> None:
        self.v = v

    @property
    def size(self) -> int:
        return self.v

    @size.setter
    def size(self, n: int) -> None:
        self.v = n

    def __len__(self) -> int:
        return 1


P.x = 1
d = {"a": 1}
del d["a"]
