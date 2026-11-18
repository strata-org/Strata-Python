"""`dunder-attribute`: a dunder method or value named explicitly.

The analysis models the protocols that call dunders, but not the dunders themselves:
`d.__delitem__("a")` would remove a key unseen, and `p.__dict__` doesn't exist on a class with
`__slots__`.
"""


class P:
    __slots__ = ("x",)

    def __init__(self) -> None:
        self.x = 1


d = {"a": 1}
d.__delitem__("a")
p = P()
v = p.__dict__
