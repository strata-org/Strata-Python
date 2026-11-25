# A private field is a field of its own class: CPython stores self.__x of C as _C__x and that of
# its subclass D as _D__x, so get() may return a D whose field _D__x has no annotation.
class C:
    def __init__(self) -> None:
        self.__x: int = 1


class D(C):
    def __init__(self) -> None:
        super().__init__()
        self.__x = object()


def get() -> C: ...
