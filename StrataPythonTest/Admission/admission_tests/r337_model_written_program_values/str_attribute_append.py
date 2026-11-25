# As str_attribute.py, appended to a model list (model-callbacks).
import lib


class S(str):
    pass


def f() -> None:
    pass


def g() -> None:
    s = S("x")
    s.upper = f
    xs = lib.mk_list()
    xs.append(lib.ident(s).upper)
