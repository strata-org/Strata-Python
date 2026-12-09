# A and L find X's __getitem__ before the write, and tuple's slot wrapper, through B, after it.
# CPython keeps their sq_item from its value before the write, so they stay iterable, though a
# class made over B isn't. The model stops with a gap at the write.
class X:
    def __getitem__(self, i):
        return i


class B:
    __getitem__ = tuple.__getitem__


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
