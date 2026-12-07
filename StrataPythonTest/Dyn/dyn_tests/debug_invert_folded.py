# Test: ~__debug__ is folded to -2, as CPython's compiler folds it once it has put True in place of __debug__, and the fold writes no __warningregistry__ into the program's module
x = ~__debug__
z = ~~__debug__


def f():
    return ~__debug__


def g(a=~__debug__):
    return a


class C:
    v = ~__debug__


w = f()
d = g()
cv = C.v
try:
    __warningregistry__
    seen = True
except NameError:
    seen = False
