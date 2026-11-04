"""`duplicate-def`: a class's name bound again at module level.

CPython raises TypeError at `A()` in `g`. The analysis keeps the class.
"""
class A:
    pass


def g() -> A:
    return A()


A = 5
x = g()
