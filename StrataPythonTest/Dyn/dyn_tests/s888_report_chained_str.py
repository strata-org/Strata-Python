# The traceback prints the context's str, which runs A.__repr__.
class A:
    def __repr__(self):
        print("A.__repr__ runs")
        return "A()"
try:
    raise ValueError(A(), 1)
except ValueError:
    raise KeyError("k")
