# list.__setitem__ and dict.__setitem__ called with a wrong number of arguments: the message starts
# with a space (" expected 2 arguments, got N"), and a keyword argument is reported first.
def t(f):
    try:
        f()
    except TypeError as e:
        print(repr(str(e)))
t(lambda: [1].__setitem__(0))
t(lambda: [1].__setitem__())
t(lambda: [1].__setitem__(0, 1, 2))
t(lambda: {}.__setitem__(1, 2, 3))
t(lambda: {}.__setitem__(1))
t(lambda: list.__setitem__([1], 0, 1, x=2))
t(lambda: dict.__setitem__({}, 1, k=2))
t(lambda: [1].__setitem__(x=1))
# The same wrapper reached by list(), through a subclass's __iter__.
class L(list):
    __iter__ = list.__setitem__
t(lambda: list(L([1, 2])))
