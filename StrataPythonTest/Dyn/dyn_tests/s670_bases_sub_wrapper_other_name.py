# Q's dict holds tuple's slot wrapper __mul__ under the name __rmul__, list's method __getitem__,
# GenericAlias's slot wrapper __getitem__ under the name __delitem__, and GenericAlias's method
# __mro_entries__ under the name __setitem__. For none of them does CPython recompute a slot from
# its value before the write, so the model follows the write.
class Y:
    pass


class B:
    pass


class Q:
    __rmul__ = tuple.__mul__
    __getitem__ = list.__getitem__
    __delitem__ = type(list[int]).__getitem__
    __setitem__ = type(list[int]).__mro_entries__


class A(Y):
    pass


class L(A, Q):
    pass


A.__bases__ = (B,)
print([k.__name__ for k in L.__mro__])
print(type(iter(L())).__name__)
