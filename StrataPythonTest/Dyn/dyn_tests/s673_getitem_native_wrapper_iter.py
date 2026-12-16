# A's __getitem__ is the slot wrapper of types.GenericAlias, which the model defines natively and
# which isn't on A's MRO, so CPython leaves A's sq_item empty and A isn't iterable. The model stops
# with a gap at iter(A()).
GA = type(list[int])


class A:
    __getitem__ = GA.__getitem__


try:
    it = iter(A())
    print("iter", type(it).__name__)
except TypeError as e:
    print("TypeError", e)
