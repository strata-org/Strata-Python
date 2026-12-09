# A subclass K of C finds A's __new__ before C.__bases__ = (B,), and B's after it.
class A:
    def __new__(cls):
        print("A.__new__", cls.__name__)
        return object.__new__(cls)
class B:
    def __new__(cls):
        print("B.__new__", cls.__name__)
        return object.__new__(cls)
class C(A): pass
class K(C): pass
K()
C.__bases__ = (B,)
K()
