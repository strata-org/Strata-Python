# An annotated assignment binds c to the model value, so the write of f into c is rejected
# (model-callbacks).
import lib


def f() -> None:
    pass

c: lib.C = lib.mk()
c.a = f
