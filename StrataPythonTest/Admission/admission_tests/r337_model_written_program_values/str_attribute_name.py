# As str_attribute.py, also through a name bound to the model call's result (model-callbacks).
import lib


class S(str):
    pass


def f() -> None:
    pass


def g() -> None:
    s = S("x")
    s.upper = f
    n = lib.holder(s)
    c = lib.mk()
    c.a = lib.ident(s).upper
    t = lib.ident(s)
    c.a = t.upper
