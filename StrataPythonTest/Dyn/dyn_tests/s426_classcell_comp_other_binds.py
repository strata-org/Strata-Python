# Functions in class-body comprehensions that use __class__ or super(), in classes that have no
# __class__ cell, where another comprehension of the body, before or after the function, binds
# __class__ and has a lambda that captures it. CPython then compiles the class, and gives the
# function a __class__ cell of the class body that type.__new__ doesn't fill, so its read of
# __class__ raises NameError. The translator rejects these functions, as it rejects them where
# CPython's compiler fails. In E, the scope pass also rejects the comprehension around the
# function, because an earlier comprehension of the class body binds __class__.
class C:
    a = [lambda: __class__ for _ in (1,)]
    b = [lambda: __class__ for __class__ in (7,)]

try:
    print(C.a[0]())
except NameError as e:
    print("NameError", e)
print(C.b[0]())
print(C.a[0].__closure__[0] is C.b[0].__closure__[0])


class B:
    def f(self):
        return 1


class D(B):
    a = [lambda self: super().f() for _ in (1,)]
    b = [lambda: __class__ for __class__ in (8,)]

try:
    print(D.a[0](D()))
except NameError as e:
    print("NameError", e)
print(D.b[0]())


class E:
    b = [lambda: __class__ for __class__ in (9,)]
    a = [lambda: __class__ for _ in (1,)]

try:
    print(E.a[0]())
except NameError as e:
    print("NameError", e)
print(E.b[0]())
