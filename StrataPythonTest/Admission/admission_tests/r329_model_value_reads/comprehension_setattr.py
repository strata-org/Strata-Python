# A comprehension's target holds the items of a model list, so the setattr of f on c is
# rejected (model-callbacks).
import lib


def f() -> None:
    pass

ys = [setattr(c, "a", f) for c in lib.mk_list()]
