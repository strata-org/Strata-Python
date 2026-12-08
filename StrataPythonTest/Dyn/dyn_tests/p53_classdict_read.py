# Classes that CPython builds with an implicit __classdict__ cell, which the translator rejects: each
# top-level class or function below is one case.
__classdict__ = "g"

class C1:
    def f(self):
        return __classdict__
print("C1", type(C1().f()).__name__)

class C2:
    def f(self):
        def g():
            return __classdict__
        return g()
print("C2", type(C2().f()).__name__)

class C3:
    lam = lambda: __classdict__
print("C3", type(C3.lam()).__name__)

class C4:
    def f(self):
        nonlocal __classdict__
        __classdict__ = 7
        return __classdict__
print("C4", C4().f())

class C5:
    __classdict__ = 5
    def f(self):
        return __classdict__
print("C5", type(C5().f()).__name__, C5.__dict__["__classdict__"])

class C7:
    global __classdict__
    def f(self):
        return __classdict__
print("C7", type(C7().f()).__name__)

class C8:
    a = 1
    class B:
        x = __classdict__
    class D:
        nonlocal __classdict__
        y = __classdict__
print("C8", type(C8.B.x).__name__, type(C8.D.y).__name__)

class C9:
    def f(self):
        class B:
            x = __classdict__
        return B.x
print("C9", type(C9().f()).__name__)

def f10():
    __classdict__ = "f"
    def g():
        return __classdict__
    class A:
        ys = [__classdict__ for _ in (1,)]
        class C:
            xs = [__classdict__ for _ in (1,)]
    return A.ys, type(A.C.xs[0]).__name__
print("comprehension in a nested class", f10())

def f11():
    __classdict__ = "f"
    def g():
        return __classdict__
    class A:
        ys = [__classdict__ for _ in (1,)]
    return A.ys
print("comprehension with a function's cell", f11())

def f12():
    __classdict__ = "f"
    def g():
        return __classdict__
    class A:
        ys = [(lambda: __classdict__)() for _ in (1,)]
    return A.ys
try:
    print("lambda in a comprehension", f12())
except UnboundLocalError as e:
    print("lambda in a comprehension: UnboundLocalError", e)

class C13:
    x = __classdict__
    def f(self):
        return __classdict__
print("C13", C13.x, type(C13().f()).__name__)

class C14:
    xs = list(__classdict__ for _ in (1,))
print("C14", type(C14.xs[0]).__name__)
