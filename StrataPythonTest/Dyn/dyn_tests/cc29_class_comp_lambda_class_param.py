# The same in a function with a parameter named __class__: the lambda gets the class's cell, not the
# parameter: rejected.
def test(__class__):
    class C:
        def m(self):
            return __class__
        fs = [lambda: __class__ for _ in (1,)]
    print(C.fs[0]() is C, C.fs[0].__closure__[0].cell_contents is C)

test(0)
