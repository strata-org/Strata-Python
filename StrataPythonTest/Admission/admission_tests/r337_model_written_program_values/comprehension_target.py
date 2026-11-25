# A comprehension binds f to c.a, an attribute of a model value (model-callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    c = lib.mk()
    print([None for c.a in [f]])
