# As in s648, with types.GenericAlias's __getitem__ in B: a slot wrapper of a class that the model
# defines natively. CPython keeps A's and L's sq_item from before the write, so they stay
# iterable, though a class made over B isn't. The model stops with a gap at the write.
GA = type(list[int])


class X:
    def __getitem__(self, i):
        return i


class B:
    __getitem__ = GA.__getitem__


class A(X):
    pass


class L(A):
    pass


A.__bases__ = (B,)


class F(B):
    pass


for c in (A, L, F):
    try:
        it = iter(c())
        print(c.__name__, "iter", type(it).__name__)
    except TypeError as e:
        print(c.__name__, "TypeError", e)
