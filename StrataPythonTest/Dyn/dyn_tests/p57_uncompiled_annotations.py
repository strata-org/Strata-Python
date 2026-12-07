# CPython 3.12's compiler doesn't compile the annotation of an annotated assignment in a function
# body, so none of its errors arise there: neither a binding of `__debug__` nor a keyword argument
# given twice.
def f(a):
    x: dict(__debug__=1)
    z: [0 for __debug__ in ()]
    w: dict(k=1, k=2)
    a[0]: dict(__debug__=1, k=1, k=2)
    (v): dict(__debug__=1) = 3
    return v


class C:
    def m(self):
        self.x: dict(k=1, k=2)
        return 4


print(f([0]), C().m())
