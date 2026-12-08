# Test: a function in a class body's comprehension reads the class's own __class__ cell, when a
# method gives the class one
class A:
    fs = [(lambda: __class__) for _ in (1,)]
    def m(self):
        return __class__
print(A.fs[0]() is A)
class B:
    def m(self):
        class A:
            fs = [(lambda: __class__) for _ in (1,)]
            def n(self):
                return __class__
        return A, A.fs[0]()
A2, c = B().m()
print(c is A2, c is B)
class P:
    def f(self):
        return "P"
class A3(P):
    fs = [(lambda s: super().f()) for _ in (1,)]
    def g(self):
        return __class__
print(A3.fs[0](A3()))
class A4:
    xs = [[(lambda: __class__) for _ in (1,)] for _ in (1,)]
    def m(self):
        return __class__
print(A4.xs[0][0]() is A4)
