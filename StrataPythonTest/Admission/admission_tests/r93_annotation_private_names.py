# Private names in annotations inside a class: CPython 3.12 renames __T to _C__T there, so the
# annotation reads a different name than the module binds.
import typing

__T = int


class C:
    def m(self, a: __T) -> None:
        pass

    def n(self) -> int:
        x: __T = 0
        return x


class D:
    def m(self, a: typing.__T) -> None:
        pass
