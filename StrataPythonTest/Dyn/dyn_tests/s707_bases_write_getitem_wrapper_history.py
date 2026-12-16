# P defines __getitem__ as a function, so C(P) has both mp_subscript and sq_item. After
# C.__bases__ = (B,), where B's __getitem__ is tuple's slot wrapper, CPython keeps C's sq_item, so
# iter(C()) gives an iterator, and its first step raises TypeError. The model stops with a gap at
# iter(C()).
class P:
    def __getitem__(self, i):
        if i < 2:
            return i
        raise IndexError(i)


class B:
    __getitem__ = tuple.__getitem__


class C(P):
    pass


C.__bases__ = (B,)
try:
    it = iter(C())
    print("iter", type(it).__name__)
    print(next(it))
except TypeError as e:
    print("TypeError", e)
