# A reversed iterator made while C's __getitem__ is P's function steps on after two writes.
# C.__bases__ = (E,) empties C's sq_item, as E has no __getitem__, and C.__bases__ = (B,), where
# B's __getitem__ is tuple's slot wrapper, leaves it empty. So CPython's next step raises
# TypeError. The model steps on with the wrapper and stops with a gap where it binds it to a C.
class P:
    def __getitem__(self, i):
        return i

    def __len__(self):
        return 3


class E:
    def __len__(self):
        return 3


class B:
    __getitem__ = tuple.__getitem__

    def __len__(self):
        return 3


class C(P):
    pass


r = reversed(C())
print(next(r))
C.__bases__ = (E,)
C.__bases__ = (B,)
try:
    print(next(r))
except TypeError as e:
    print("TypeError", e)
