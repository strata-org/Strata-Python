# As chained.py, with the write made by setattr.
import lib


def f() -> None:
    pass


c = d = lib.mk()
setattr(c, "a", f)
