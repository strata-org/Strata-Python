# Calls of built-in types inside the semantics' own dispatch: raise of a class, a property whose
# getter is str, and type.__call__ of str; each gives what CPython gives.
class S(str):
    def __init__(self, *a):
        print("S.__init__", len(a))


class B:
    def __str__(self):
        return S("y")

    p = property(str)


try:
    raise KeyError
except LookupError as x:
    print("caught", type(x).__name__, x.args)
try:
    raise OSError
except OSError as x:
    print("caught", type(x).__name__, x.args)
r = B().p
print(type(r).__name__, r)
r2 = type.__call__(str, B())
print(type(r2).__name__, r2)
