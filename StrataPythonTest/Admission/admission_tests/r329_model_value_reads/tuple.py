# The tuple assignment binds c to the model value, so the write of f into c is rejected
# (model-callbacks).
import lib


def f() -> None:
    pass


c, e = lib.mk(), 0
c.a = f
