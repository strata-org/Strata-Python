# e is bound to an attribute of an item of a model list (model-callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    xs = lib.mk_list()
    e = xs[0].nxt
    e.a = f
    d = lib.mk()
    d.a = e.a
