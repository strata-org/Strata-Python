# B's __getitem__ is tuple's slot wrapper, and tuple isn't on B's MRO. After C.__bases__ = (B,),
# CPython leaves C's sq_item empty, so reversed(C()) raises TypeError. The model stops with a gap
# at reversed(C()).
class A:
    def __len__(self):
        return 0


class B:
    __getitem__ = tuple.__getitem__

    def __len__(self):
        return 0


class C(A):
    pass


C.__bases__ = (B,)
try:
    print(list(reversed(C())))
except TypeError as e:
    print("TypeError", e)
