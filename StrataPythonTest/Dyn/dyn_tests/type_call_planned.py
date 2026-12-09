# Calls of built-in types through py.call: OSError() makes a FileNotFoundError; KeyError's __new__
# is LookupError's; reversed() makes an object of another class, with no __init__ to run. Last,
# str() whose result's class is a subclass of str with an __init__: CPython runs that __init__ on
# this cold call site but skips it on a specialised one, so the semantics stops with a gap there.
class S(str):
    def __init__(self, *a):
        print("S.__init__", len(a))


class A:
    def __str__(self):
        return S("x")


e = OSError(2, "x")
print(type(e).__name__, e.errno, e.strerror, str(e))
k = KeyError("k")
print(type(k).__name__, repr(k), str(k))
it = reversed([1, 2, 3])
print(type(it).__name__, list(it))
g = ExceptionGroup("m", [ValueError(1)])
print(type(g).__name__, len(g.exceptions))
print(str(5), int("7"), type(bool(5)).__name__)
r = str(A())
print(type(r).__name__, r)
