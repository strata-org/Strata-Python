# As iadd_radd.py, with x bound to the model value by a plain assignment.
import lib


def f() -> None:
    pass


x = lib.mk()
x.a = f
