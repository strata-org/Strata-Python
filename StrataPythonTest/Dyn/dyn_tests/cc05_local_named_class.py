# A function's own variable named __class__, captured by a nested function, is a cell like any other.
def f():
    __class__ = 5
    def g():
        return __class__
    return g
print(f()())
class C:
    def m(self):
        __class__ = 7
        def g():
            return __class__
        return g
    def n(self):
        def g():
            return __class__
        return g
print(C().m()(), C().n()() is C)
def h():
    __class__ = int
    class D:
        z = __class__
        def k(self):
            return __class__
    return D.z, D().k() is D
print(h())
