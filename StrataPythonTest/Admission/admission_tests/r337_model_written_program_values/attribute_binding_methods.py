# As attribute_binding_dict.py, with mutating methods (model-callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    c = lib.mk()
    pg = c.pg
    pg.update({"k": f})
    pg.setdefault("j", f)
    total = lib.count()
    total += pg["k"]
