# As method.py, with the class's method named other.
import lib


def f() -> None:
    pass


c = lib.mk()


class C:
    def other(self) -> int:
        return 7

    def m(self) -> None:
        setattr(c, "a", f)
