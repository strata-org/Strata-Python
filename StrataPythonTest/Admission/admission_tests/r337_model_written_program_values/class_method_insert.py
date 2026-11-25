# As class_method_append.py, with list.insert and list.extend (model-callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    xs = lib.mk_list()
    list.insert(xs, 0, f)
    list.extend(xs, [f])
