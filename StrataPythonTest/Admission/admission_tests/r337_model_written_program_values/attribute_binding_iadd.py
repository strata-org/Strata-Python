# As attribute_binding_dict.py, with |= (model-callbacks).
import lib


def f() -> None:
    pass


def g() -> None:
    c = lib.mk()
    pg = c.pg
    pg |= {"k": f}
