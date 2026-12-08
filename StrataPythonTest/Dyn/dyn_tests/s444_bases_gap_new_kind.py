# A write after which the class's __new__ is a built-in one where it was a Python function stops with
# a gap.
class N:
    def __new__(cls, *args):
        print("N.__new__", cls.__name__, args)
        return object.__new__(cls)
class O: pass
class C(N): pass
print(type(C(1)).__name__)
C.__bases__ = (O,)
try:
    print(type(C(1)).__name__)
except TypeError as e:
    print("TypeError", e)
