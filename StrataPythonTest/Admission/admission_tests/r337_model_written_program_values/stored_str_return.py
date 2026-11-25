# As stored_str_field.py, with s given back by a model call without arguments (model-callbacks).
import lib


def f() -> None:
    print("program code runs")


class S(str):
    pass


def g() -> None:
    s = S("x")
    s.upper = f
    lib.set_name(s)
    d = lib.mk()
    d.a = lib.get_name().upper
