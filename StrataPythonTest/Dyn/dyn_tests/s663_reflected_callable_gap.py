# A list subclass whose __add__ was set and then deleted, and a subclass of it whose __radd__ is a
# callable instance: CPython's number slot stays generic and calls it, but the model doesn't check
# that reading the instance runs no user code: a gap.
def f(self, o):
    return "f"
class L(list):
    pass
L.__add__ = f
del L.__add__
class C:
    def __call__(self, o):
        print("C.__call__", type(o).__name__)
        return "C"
    def __ne__(self, other):
        print("C.__ne__")
        return True
class R(L):
    __radd__ = C()
print(L([1]) + R([2]))
