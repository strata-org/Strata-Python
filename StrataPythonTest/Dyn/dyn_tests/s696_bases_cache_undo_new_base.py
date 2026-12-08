# After an undo whose own mro() looked K up, writes to the new base V (not in K's old MRO) and to
# K itself run: CPython's method cache stays right for both.
class U:
    foo = 1
class V:
    foo = 10
armed = False
class M(type):
    def mro(cls):
        if armed:
            getattr(cls, "foo", None)
            raise ValueError("stop")
        return type.mro(cls)
class K(U, metaclass=M):
    pass
U.zzz = 0
armed = True
try:
    K.__bases__ = (V,)
except ValueError as e:
    print("ValueError", e)
armed = False
V.foo = 20
print(K.foo, V.foo)
K.foo = 3
print(K.foo)
del K.foo
print(K.foo)
