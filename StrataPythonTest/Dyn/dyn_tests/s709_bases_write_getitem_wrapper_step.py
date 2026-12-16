# An iterator made while C's __getitem__ is P's function steps on after two writes.
# C.__bases__ = (E,) empties C's sq_item, as E has no __getitem__, and C.__bases__ = (B,), where
# B's __getitem__ is tuple's slot wrapper, leaves it empty. So CPython's next step raises
# TypeError. The model steps on with the wrapper and stops with a gap where it binds it to a C.
class P:
    def __getitem__(self, i):
        if i < 3:
            return i
        raise IndexError(i)


class E:
    pass


class B:
    __getitem__ = tuple.__getitem__


class C(P):
    pass


it = iter(C())
print(next(it))
C.__bases__ = (E,)
C.__bases__ = (B,)
try:
    print(next(it))
except TypeError as e:
    print("TypeError", e)
