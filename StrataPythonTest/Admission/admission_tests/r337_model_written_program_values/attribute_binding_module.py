# As attribute_binding.py, with n bound at module level (model-callbacks).
import lib


def f() -> None:
    pass


c = lib.mk()
n = c.nxt


def g() -> None:
    n.a = f
    d = lib.mk()
    d.a = n.a
