# As stored_str_field.py, stored by a model method called through its class (model-callbacks).
import lib


def f() -> None:
    print("program code runs")


class S(str):
    pass


def g() -> None:
    s = S("x")
    s.upper = f
    c = lib.mk()
    k = lib.C.set_name(c, s)
    d = lib.mk()
    d.a = c.name.upper
