# As attribute_binding.py, with an annotated binding (model-callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    c = lib.mk()
    n: lib.C = c.nxt
    n.a = f
    d = lib.mk()
    d.a = n.a
