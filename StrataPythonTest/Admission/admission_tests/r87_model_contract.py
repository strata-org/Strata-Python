# A use of a PySpec model function, method or class is rejected when the value that it gives the
# program may hold a value of a type that the pass doesn't follow. A positional argument after a
# starred one picks no overload, and a class variable may stand for a model function or method.
# A name that the model imports from a module outside the model set gives a value that the models
# don't follow, and a class variable bound to a type alias is an alias. The model of a function or
# a method doesn't say what its attributes are, so reading one is rejected. The __init__ of a
# class whose model declares none has no declaration either. A model function is only called:
# any other use of it is rejected. A class object, type[C], is open. A TypedDict is open when a value's
# type is open, or when it is the bare typing.TypedDict.
# Raising a model exception is rejected too: its base Exception holds values of any type.
import lib
from lib import open_fn
from lib import Y
from lib import ok_fn


a = open_fn()
b = lib.untyped()
c = lib.obj_fn()
d = lib.ok_fn()
e = lib.mk()
f = lib.A()
g = lib.M.run
h = lib.pick("open")
w = lib.pick(other="closed")


def use(name: str) -> None:
    lib.pick(name)


try:
    lib.ok_fn()
except lib.Err as err:
    r = err.response

xs = ["p", "z"]
s = lib.sel(*xs, "x")
cv_fn = lib.C.K()
cv_method = lib.C.J()
cv_builtin = lib.C.L
cv_ghost = lib.C.G
cv_alias = lib.C.T
cv_alias_test = isinstance(1, lib.C.T)
ext = lib.Y
ext_from = Y
ext_call = lib.Y()
cv_ext = lib.C.Q
fn_attr = lib.ok_fn.cache
fn_attr_call = lib.ok_fn.cache()
fn_from_attr = ok_fn.extra
method_attr = lib.M.ok.x
fn_dunder = lib.ok_fn.__name__
init_read = lib.Good.__init__
init_call = lib.Good.__init__(object())
fresh_good = lib.Good()


def call_it(g):
    return g.cache_info()


passed = call_it(lib.ok_fn)
listed = [lib.ok_fn]
printed = str(lib.ok_fn)
subscripted = lib.ok_fn[int]
cls_obj = lib.get_cls()
td_any = lib.td_any()
td_bare = lib.td_bare()


def fail(x: int) -> int:
    if x < 0:
        raise lib.E2()
    return x
