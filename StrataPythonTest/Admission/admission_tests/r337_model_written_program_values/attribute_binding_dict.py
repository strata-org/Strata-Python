# pg is bound to a dict field of a model value, so the write of f into it is rejected (model-
# callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    c = lib.mk()
    pg = c.pg
    pg["k"] = f
    page = lib.page()
    page["Count"] = pg["k"]
