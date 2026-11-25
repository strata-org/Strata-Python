# As plain.py, with the value in a starred list display.
import lib


def f() -> None:
    pass


c = lib.mk()
setattr(c, "a", *[f])
