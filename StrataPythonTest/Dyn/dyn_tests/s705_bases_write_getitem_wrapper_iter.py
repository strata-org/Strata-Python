# B's __getitem__ is tuple's slot wrapper, and tuple isn't on B's MRO. After C.__bases__ = (B,),
# CPython recomputes C's slots from C's empty ones and leaves sq_item empty, so iter(C()) raises
# TypeError. The model stops with a gap at iter(C()).
class A:
    pass


class B:
    __getitem__ = tuple.__getitem__


class C(A):
    pass


C.__bases__ = (B,)
print([k.__name__ for k in C.__mro__])
try:
    it = iter(C())
    print("iter", type(it).__name__)
except TypeError as e:
    print("TypeError", e)
