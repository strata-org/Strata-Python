# s.upper is f, which hides str.upper, and the library may give s back: a load of an attribute of a
# model call's result isn't a constant (model-callbacks).
import lib


class S(str):
    pass


def f() -> None:
    pass


def g() -> None:
    s = S("x")
    s.upper = f
    c = lib.mk()
    c.a = lib.ident(s).upper
