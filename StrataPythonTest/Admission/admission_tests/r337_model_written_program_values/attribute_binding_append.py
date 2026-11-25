# ks is bound to a list field of a model value, so appending f to it is rejected (model-callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    c = lib.mk()
    ks = c.kids
    ks.append(f)
    xs = lib.mk_list()
    xs.append(ks[0])
