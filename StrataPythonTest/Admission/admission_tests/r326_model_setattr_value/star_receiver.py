# As plain.py, with the receiver in a starred list display.
import lib


def f() -> None:
    pass


c = lib.mk()
setattr(*[c], "a", f)
