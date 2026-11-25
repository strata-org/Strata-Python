# A for loop binds f to c.a, an attribute of a model value (model-callbacks).
import lib


def f() -> None:
    pass


class K:
    pass


def g() -> None:
    c = lib.mk()
    for c.a in [f]:
        pass
