# Test: a class body that declares __classcell__ global or nonlocal stores its cell there, so
# __build_class__ raises CPython's RuntimeError; a class nested in a class body reads the outer
# class's cell while it is still empty, also when only it needs the cell
try:
    class A:
        global __classcell__
        def f(self):
            return __class__
except RuntimeError as e:
    print(e)
print(type(__classcell__).__name__)
def outer():
    __classcell__ = "outer"
    def keep():
        return __classcell__
    class C:
        nonlocal __classcell__
        def f(self):
            return __class__
    return C, keep()
try:
    outer()
except RuntimeError as e:
    print(e)
try:
    class P:
        def m(self):
            return __class__
        class Q:
            c = __class__
except NameError as e:
    print(e)
try:
    class P2:
        class Q:
            c = __class__
except NameError as e:
    print(e)
class P3:
    class Q:
        def m(self):
            return __class__
print(P3.Q().m() is P3.Q)
def run():
    class B:
        def outer(self):
            class D:
                c = __class__
                def m(self):
                    return __class__
            return D
    D = B().outer()
    return D.c is B, D().m() is D
print(run())
