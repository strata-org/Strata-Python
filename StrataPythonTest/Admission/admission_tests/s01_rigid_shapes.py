# Writes that change an object's set of attributes or replace its namespace or code.
class C:
    pass


def g():
    pass


o = C()
name = "x"
del o.x
setattr(o, name, 1)
delattr(o, "y")
o.__setattr__(name, 1)
s = setattr
bs = o.__setattr__
d = o.__dict__
g.__code__ = g.__code__
g.calls = 0
C.extra = 1
setattr(C, "__del__", g)


class K:
    __p = 1
    x: int


K.__p = 2
K.x = 1
setattr.__call__(o, name, 1)
del g.__wrapped__
