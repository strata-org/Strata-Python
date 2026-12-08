# Zero-argument super() in a method whose __class__ cell holds a value that is not a type: CPython
# raises RuntimeError "super(): __class__ is not a type (T)", T the tp_name of the value's class,
# for super().f() and for a bare super(), and for super().f() in a nested function or a lambda
# that reads the cell. A deleted first argument is checked first.
class B:
    def f(self): return "B"
class A(B):
    def f(self): return super().f()
    def h(self): return super()
    def bare(self):
        del self
        return super()
    def attr(self):
        del self
        return super().f()
    def nested(self):
        def g(x): return super().f()
        return g(self)
    def lam(self):
        return (lambda y: super().f())(self)
    def setc(self, v):
        nonlocal __class__
        __class__ = v
class X: pass
class AVeryLongClassNameThatIsMuchLongerThanFiftyBytesInTotalLengthAndMore: pass
a = A()
a.setc(5)
for meth in (a.f, a.h, a.bare, a.attr, a.nested, a.lam):
    try:
        print(meth())
    except Exception as e:
        print(type(e).__name__, e)
for v in (X(), AVeryLongClassNameThatIsMuchLongerThanFiftyBytesInTotalLengthAndMore(), {}):
    a.setc(v)
    try:
        a.f()
    except RuntimeError as e:
        print(e)
a.setc(A)
print(a.f(), type(a.h()).__name__, a.nested(), a.lam())
