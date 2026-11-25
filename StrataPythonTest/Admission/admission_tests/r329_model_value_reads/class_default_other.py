# As class_default.py, with the class's method named other.
import lib


def f() -> None:
    pass


c = lib.mk()


class C:
    def m(self, d=setattr(c, "a", f)) -> None:
        pass

    def other(self) -> int:
        return 7
