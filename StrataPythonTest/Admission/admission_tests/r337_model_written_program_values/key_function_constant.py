# An item store writes its key too: f becomes a key of a model dict (model-callbacks).
import lib


def f() -> None:
    pass


class K:
    pass


def g() -> None:
    d = lib.page()
    d[f] = 1
