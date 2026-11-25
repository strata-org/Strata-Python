# Only a literal value may bind __slots__: the instance's attributes would depend on run-time
# values. A slot named __dict__ lets writes add attributes.
def names() -> tuple:
    return ("a", "b")


class P:
    __slots__ = names()


class Q:
    __slots__ = ("a", "b")


class R:
    __slots__, y = names(), 1


class S:
    y = (__slots__ := names())


class T:
    def __slots__(self) -> None:
        pass


class U:
    __slots__: tuple = names()


class V:
    __slots__ += ("a",)


class W:
    __slots__ = (*names(),)


class X:
    __slots__ = ["a", "b"]


class Y:
    __slots__ = "a"


class Z:
    __slots__: tuple = ("a",)


class D:
    __slots__ = ("x", "__dict__")
