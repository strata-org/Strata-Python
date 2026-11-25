# As plain.py, with every argument in one starred list display.
import lib


def f() -> None:
    pass


c = lib.mk()
setattr(*[c, "a", f])
