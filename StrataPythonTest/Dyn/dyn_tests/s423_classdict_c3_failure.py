# Test: a class whose method reads __classdict__ and whose bases have no C3 order: CPython puts the
# class's own dict in the cell before it computes the MRO, so a method saved by the body reads the
# failed class's dict
saved = []
class P:
    pass
class Q(P):
    pass
try:
    class C(P, Q):
        x = 1
        def f(self):
            return __classdict__
        saved.append(f)
except TypeError as e:
    print(e)
h = saved[0](None)
print(type(h).__name__, "x" in h, "__qualname__" in h)
del h
