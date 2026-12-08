# super(A), CPython's unbound super object: the model stops with a gap.
class A:
    pass


print(type(super(A)).__name__)
