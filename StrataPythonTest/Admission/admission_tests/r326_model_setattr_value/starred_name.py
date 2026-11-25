# As plain.py, with the name and the value in one starred list display.
import lib


def f() -> None:
    pass


c = lib.mk()
setattr(c, *["a", f])
