# As attribute_binding.py, with a model method that reads the field back (model-callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    c = lib.mk()
    n = c.nxt
    n.a = f
    d = lib.mk()
    d.a = lib.C.get_a(n)
