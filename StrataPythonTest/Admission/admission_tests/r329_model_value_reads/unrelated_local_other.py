# As unrelated_local.py, with the unused function's local spelled d.
import lib


def f() -> None:
    pass


c = lib.mk()
c.a = f


def unused() -> None:
    d = 1
