# Two NaNs as a class's and its subclass's __radd__: they differ by !=, but CPython says equal
# when they are one object, which the model can't tell: a gap.
class A:
    def __add__(self, o):
        print("A.__add__")
        return 1
    __radd__ = float("nan")
class B(A):
    pass
print(A() + B())
