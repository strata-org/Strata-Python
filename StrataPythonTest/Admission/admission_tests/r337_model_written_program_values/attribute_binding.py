# n is bound to an attribute of a model value, so the write of f into n is rejected, and so is its
# read back (model-callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    c = lib.mk()
    n = c.nxt
    n.a = f
    d = lib.mk()
    d.a = n.a
