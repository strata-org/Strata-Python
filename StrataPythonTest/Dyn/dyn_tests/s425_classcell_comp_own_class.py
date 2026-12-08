# Lambdas in class-body comprehensions that read __class__, in classes whose bodies have their own
# __class__: a cell that an earlier comprehension binds, or the method's __class__. CPython gives
# the lambdas in b and fs the class's cell, but the scope pass rejects their comprehensions, as it
# rejects one that reads the class body's own __class__ itself.
class C:
    def m(self):
        return __class__
    a = [lambda: __class__ for __class__ in (7,)]
    b = [lambda: __class__ for _ in (1,)]

print(C.a[0](), C.b[0]() is C, C().m() is C)

class B:
    def m(self):
        z = __class__
        class A:
            y = __class__
            def n(self):
                return __class__
            fs = [lambda: __class__ for _ in (1,)]
        return A

A = B().m()
print(A.y is B, A.fs[0]() is A, A().n() is A)
