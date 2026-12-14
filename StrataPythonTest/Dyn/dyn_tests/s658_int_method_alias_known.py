# int's __floor__, __ceil__, __trunc__ and conjugate are one C function, so two of them bound to one
# object are equal in CPython, on an int as on an instance of a subclass of int. The model compares
# built-in methods by name: a known bug.
class C(int):
    pass
x = C(5)
print(x.__floor__ == x.__ceil__, x.__trunc__ != x.conjugate)
print(True.__floor__ == True.__ceil__, (5).__floor__ != (5).conjugate)
