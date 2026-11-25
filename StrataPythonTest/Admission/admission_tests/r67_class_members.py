# A class's members are fixed by its class statement (SHAPE-1), also through an alias; a class
# body holds only methods, fields without defaults, a literal __slots__ and a docstring
# (SHAPE-2); the class graph's links are fixed (SHAPE-3); and no attribute hook or __new__
# (SHAPE-4). A field name is bound once in its body, and no builtin object gets attributes.
class K:
    def m(self) -> int:
        return 1


def other(self) -> int:
    return 2


K.m = other
A = K
A.m = other


class Counts:
    total = 0
    x: int = 0
    __slots__ = "x"


class L:
    pass


k = K()
k.__class__ = L
L.__bases__ = (K,)


class Hooks:
    def __getattr__(self, name):
        return 1

    def __setattr__(self, name, value) -> None:
        pass

    def __new__(cls):
        return cls


class Clash:
    x: int

    def x(self) -> int:
        return 1


len.x = 1
