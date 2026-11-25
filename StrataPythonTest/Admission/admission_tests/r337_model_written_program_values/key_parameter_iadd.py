# An augmented item store writes its key too, here a parameter (model-callbacks).
import lib


def f() -> None:
    pass


def g(k: object) -> None:
    d = lib.page()
    d[k] += lib.count()
