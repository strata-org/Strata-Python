# list.append called through the class writes f into its first argument, a model list (model-
# callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    xs = lib.mk_list()
    list.append(xs, f)
    ys = lib.mk_list()
    ys.append(xs[0])
