# A chained assignment binds both c and d to the model value, so the write of f into c is
# rejected (model-callbacks).
import lib


def f() -> None:
    pass


c = d = lib.mk()
c.a = f
