# k iterates over a list field of a model value, so the write of f into k is rejected (model-
# callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    c = lib.mk()
    for k in c.kids:
        k.a = f
