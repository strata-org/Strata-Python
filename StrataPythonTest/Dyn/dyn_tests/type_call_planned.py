# Calls of built-in types through py.call: the result of str() whose class is a subclass of str
# runs that class's __init__; OSError() makes a FileNotFoundError; KeyError's __new__ is
# LookupError's; reversed() makes an object of another class, with no __init__ to run.
class S(str):
    def __init__(self, *a):
        print("S.__init__", len(a))


class A:
    def __str__(self):
        return S("x")


r = str(A())
print(type(r).__name__, r)
e = OSError(2, "x")
print(type(e).__name__, e.errno, e.strerror, str(e))
k = KeyError("k")
print(type(k).__name__, repr(k), str(k))
it = reversed([1, 2, 3])
print(type(it).__name__, list(it))
g = ExceptionGroup("m", [ValueError(1)])
print(type(g).__name__, len(g.exceptions))
print(str(5), int("7"), type(bool(5)).__name__)
