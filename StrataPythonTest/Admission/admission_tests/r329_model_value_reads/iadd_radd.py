# x += lib.mk() runs the model class's __radd__, which may give the instance itself, so the write
# of f into x is rejected (model-callbacks). The rule reads a name's bindings in any order, so
# x += lib.mk() counts as a write into x too.
import lib


def f() -> None:
    pass


x = 0
x += lib.mk()
x.a = f
