# As key_function_constant.py, with a model call's result as the value (model-callbacks).
import lib


def f() -> None:
    pass


class K:
    pass


def g() -> None:
    d = lib.page()
    d[f] = lib.count()
