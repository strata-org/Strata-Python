"""`duplicate-def`: a def and a class with the same name.

CPython keeps the class, so `x + 1` raises TypeError. The analysis keeps the def.
"""
def A() -> int:
    return 1


class A:
    pass


x = A()
y = x + 1
