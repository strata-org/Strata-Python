# A cell object that the program writes into a class's namespace as __classdictcell__: CPython's
# type.__new__ fills the cell with the class's own dict and removes the name, and the model stops
# with a gap.
def f(x):
    class C:
        __classdictcell__ = (lambda: x).__closure__[0]
    print(isinstance(x, dict), hasattr(C, "__classdictcell__"))

f(None)
