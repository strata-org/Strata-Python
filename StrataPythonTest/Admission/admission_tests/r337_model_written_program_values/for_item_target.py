# A for loop binds f to an item of a model list (model-callbacks).
import lib


def f() -> None:
    pass


class K:
    pass


def g() -> None:
    xs = lib.mk_list()
    for xs[0] in [f]:
        pass
