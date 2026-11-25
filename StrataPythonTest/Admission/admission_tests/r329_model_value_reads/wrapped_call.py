# c holds what a call of wrap on a model value gives, which may be that value, so the write of
# f into c is rejected (model-callbacks).
import lib


def f() -> None:
    pass

def wrap(v: lib.C) -> lib.C:
    return v


c = wrap(lib.mk())
c.a = f
