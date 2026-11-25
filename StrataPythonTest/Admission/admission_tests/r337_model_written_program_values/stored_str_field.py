# The library keeps s, whose upper attribute is f, in a field: a load of an attribute of that field
# isn't a constant (model-callbacks).
import lib


def f() -> None:
    print("program code runs")


class S(str):
    pass


def g() -> None:
    s = S("x")
    s.upper = f
    c = lib.mk()
    lib.put(c, s)
    d = lib.mk()
    d.a = c.name.upper
