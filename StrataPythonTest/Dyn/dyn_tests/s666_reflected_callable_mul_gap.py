# A list subclass whose __mul__ was set and then deleted, and a subclass of it whose __rmul__ is a
# callable instance: CPython's number slot stays generic, so it compares the instance with list's
# __rmul__ through the instance's __ne__ and then calls it. The model doesn't run that comparison
# here: a gap.
def f(self, o):
    return "f"
class L(list):
    pass
L.__mul__ = f
del L.__mul__
class C:
    def __call__(self, o):
        print("C.__call__", type(o).__name__)
        return "C"
    def __ne__(self, other):
        print("C.__ne__")
        return True
class R(L):
    __rmul__ = C()
print(L([1]) * R([2]))
