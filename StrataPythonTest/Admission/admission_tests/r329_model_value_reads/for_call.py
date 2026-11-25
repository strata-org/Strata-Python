# c is an element of a list that a model function gives, so the write of f into c is rejected
# (model-callbacks).
import lib


def f() -> None:
    pass


for c in lib.mk_list():
    c.a = f
