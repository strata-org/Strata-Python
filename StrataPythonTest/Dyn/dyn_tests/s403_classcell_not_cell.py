# Test: a __classcell__ that is not a cell gets CPython's TypeError; the class body's own store of
# its cell replaces a value that the body gave __classcell__ before
try:
    class A:
        __classcell__ = 1
except TypeError as e:
    print(e)
class X:
    pass
try:
    class B:
        __classcell__ = X()
except TypeError as e:
    print(e)
class C:
    __classcell__ = 1
    def f(self):
        return __class__
print(C().f() is C)
