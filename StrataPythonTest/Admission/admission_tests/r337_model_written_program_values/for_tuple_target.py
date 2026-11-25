# A for loop's tuple target binds f to c.a (model-callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    c = lib.mk()
    for c.a, y in [(f, 1)]:
        pass
