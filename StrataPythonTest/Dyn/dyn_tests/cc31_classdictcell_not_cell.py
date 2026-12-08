# A value that is not a cell, in a class's namespace as __classdictcell__: CPython's type.__new__
# raises TypeError, and the model stops with a gap.
try:
    class C:
        __classdictcell__ = 5
    print(hasattr(C, "__classdictcell__"))
except TypeError as e:
    print("TypeError", e)
