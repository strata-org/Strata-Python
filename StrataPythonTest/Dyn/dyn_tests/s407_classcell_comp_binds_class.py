# Test: a class body's comprehension that binds __class__ itself keeps its own cell for the
# functions in it, and the class's methods keep the class's cell
class A:
    fs = [(lambda: __class__) for __class__ in range(3)]
    def m(self):
        return __class__
print([f() for f in A.fs], A().m() is A)
class B:
    fs = [(lambda: __class__) for __class__ in range(3)]
print([f() for f in B.fs])
class P:
    def f(self):
        return "P"
class Q(P):
    def f(self):
        return "Q"
class C(Q):
    gs = [(lambda self: super().f()) for __class__ in (Q,)]
    def m(self):
        return super().f()
print(C.gs[0](C()), C().m())
class D:
    fs = [f for f in [lambda: __class__] for __class__ in (0,)]
    gs = [f for __class__ in (0,) for f in [lambda: __class__]]
    def m(self):
        return __class__
print(D.fs[0]() is D, D.gs[0](), D().m() is D)
saved = []
class E:
    try:
        fs = [saved.append(lambda: __class__) or 1 // __class__ for __class__ in (1, 2, 0)]
    except ZeroDivisionError:
        pass
    def m(self):
        return __class__
print(saved[0](), E().m() is E)
class F:
    gs = [(lambda self: super()) for __class__ in (5,)]
    def m(self):
        return __class__
try:
    F.gs[0](F())
except RuntimeError as e:
    print(e)
