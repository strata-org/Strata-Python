# x is an element of a list that a model function gives, so the write of f into x is rejected
# (model-callbacks).
import lib


def f() -> None:
    pass


x = lib.mk_list()[0]
x.a = f
