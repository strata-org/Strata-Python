# list.append called through the class with a starred first argument, in a module that a model
# value may reach: the starred argument may hold the receiver, so every argument counts as written
# (model-callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    xs = lib.mk_list()
    args = [xs, 1]
    list.append(*args)
