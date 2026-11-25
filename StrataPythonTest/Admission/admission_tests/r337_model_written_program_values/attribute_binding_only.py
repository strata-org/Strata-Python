# As attribute_binding.py, with only the write through n (model-callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    c = lib.mk()
    n = c.nxt
    n.a = f
