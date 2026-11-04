"""`duplicate-method`: a class body defines a method twice.

CPython keeps the second, so `a.m()` raises ValueError. The analysis keeps the first.
"""
class A:
    def m(self) -> int:
        return 1

    def m(self) -> int:
        raise ValueError("x")


a = A()
y = a.m()
