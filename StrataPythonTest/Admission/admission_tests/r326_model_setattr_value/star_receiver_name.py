# As plain.py, with the receiver and the name in one starred list display.
import lib


def f() -> None:
    pass


c = lib.mk()
setattr(*[c, "a"], f)
