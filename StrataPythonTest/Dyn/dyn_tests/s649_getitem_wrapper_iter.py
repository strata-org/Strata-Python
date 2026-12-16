# A's __getitem__ is tuple's slot wrapper, and tuple isn't on A's MRO, so CPython leaves A's
# sq_item empty and A isn't iterable. M's __getitem__ is list's method, which fills it. The model
# stops with a gap at iter(A()).
class M:
    __getitem__ = list.__getitem__


class A:
    __getitem__ = tuple.__getitem__


for c in (M, A):
    try:
        it = iter(c())
        print(c.__name__, "iter", type(it).__name__)
    except TypeError as e:
        print(c.__name__, "TypeError", e)
