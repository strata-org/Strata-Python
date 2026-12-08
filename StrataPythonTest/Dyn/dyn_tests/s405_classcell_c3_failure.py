# Test: a class whose method reads __class__ and whose bases have no C3 order: CPython puts the
# class in the cell before it computes the MRO, so a method saved by the body sees the failed class
saved = []
class P:
    pass
class Q(P):
    pass
try:
    class C(P, Q):
        def f(self):
            return __class__
        saved.append(f)
except TypeError as e:
    print(e)
c = saved[0](None)
print(c, c.__name__, c.__mro__)
