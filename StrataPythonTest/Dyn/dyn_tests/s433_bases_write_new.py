# __new__ across a write to __bases__: from object's to a Python function, and from one Python
# function to another.
class O: pass
class N:
    def __new__(cls, *args):
        print("N.__new__", cls.__name__, args)
        return object.__new__(cls)
    def __init__(self, *args):
        pass
class P:
    def __new__(cls, *args):
        print("P.__new__", cls.__name__, args)
        return object.__new__(cls)
    def __init__(self, *args):
        pass
class C(O): pass
try:
    C(1)
except TypeError as e:
    print("TypeError", e)
C.__bases__ = (N,)
print(type(C(1)).__name__)
C.__bases__ = (P,)
print(type(C(2)).__name__)
