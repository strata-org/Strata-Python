# A dunder named in __slots__, or defined with a decorator, makes no plain method: in CPython
# 3.12, `if b:` raises AttributeError for the slot __bool__, c.x raises it for the slot
# __getattribute__, and len(n) raises TypeError for the property __len__.
class B:
    __slots__ = ("x", "__bool__")

    def __init__(self) -> None:
        self.x = 1


class C:
    __slots__ = ["x", "__getattribute__"]

    def __init__(self) -> None:
        self.x = 1


class N:
    def __init__(self) -> None:
        self.x = 1

    @property
    def __len__(self) -> int:
        return 3


b = B()
if b:
    print(C().x)
print(len(N()))
