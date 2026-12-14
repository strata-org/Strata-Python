# Test: ~True and ~False written in the source are folded to -2 and -1, as CPython's compiler folds them, and the fold writes no __warningregistry__ into the program's module
x = ~True
y = ~False
z = ~~True
n = -~True
t = f"{~True=}"


def f():
    return ~True


def g(a=~False):
    return a


class C:
    v = ~True


w = f()
d = g()
cv = C.v
if x > 0:
    q = ~False
try:
    __warningregistry__
    seen = True
except NameError:
    seen = False
