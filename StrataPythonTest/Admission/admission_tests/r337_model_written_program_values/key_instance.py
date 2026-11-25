# As key_function.py, with an instance of a program class as the key (model-callbacks).
import lib


def f() -> None:
    pass


class K:
    pass


def g() -> None:
    d = lib.page()
    d[K()] = lib.count()
