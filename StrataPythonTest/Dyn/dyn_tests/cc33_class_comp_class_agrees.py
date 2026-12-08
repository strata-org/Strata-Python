# Class-body comprehensions whose __class__ is not the class's cell: a direct read, which reads the
# global, a lambda's own parameter named __class__, and a comprehension that binds __class__.
# CPython and the translation agree on them.
class A:
    try:
        xs = [__class__ for _ in (1,)]
    except NameError as e:
        xs = "NameError"

class C:
    fs = [(lambda __class__: __class__)(5) for _ in (1,)]
    gs = [lambda: (lambda __class__: __class__)(6) for _ in (1,)]

class D:
    def m(self):
        return __class__
    fs = [lambda: __class__ for __class__ in (1,)]
    def n(self):
        return __class__

print(A.xs, C.fs, C.gs[0](), D().m() is D, D.fs[0](), D().n() is D)
