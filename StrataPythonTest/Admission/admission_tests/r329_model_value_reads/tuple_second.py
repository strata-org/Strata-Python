# A tuple assignment whose value holds a model call counts each target as a possible model
# value, e too, so the write of f into e is rejected (model-callbacks).
import lib


def f() -> None:
    pass

c, e = lib.mk(), 0
e.a = f
