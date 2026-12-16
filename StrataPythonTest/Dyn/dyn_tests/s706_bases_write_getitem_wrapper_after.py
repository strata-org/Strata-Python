# B gets tuple's slot wrapper as its __getitem__ after C.__bases__ = (B,). CPython then updates
# the slots of B and C, and leaves sq_item empty, so iter(C()) raises TypeError. The model stops
# with a gap at iter(C()).
class A:
    pass


class B:
    pass


class C(A):
    pass


C.__bases__ = (B,)
B.__getitem__ = tuple.__getitem__
try:
    it = iter(C())
    print("iter", type(it).__name__)
except TypeError as e:
    print("TypeError", e)
