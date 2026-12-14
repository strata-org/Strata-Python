# A list subclass R whose __mul__ was set and then deleted, on the right of a plain list subclass:
# CPython's number slot of R stays generic, so it calls list.__rmul__(r, l) first, which raises.
# The class dicts no longer show it: a gap.
def f(self, o):
    return 'f'
class L(list):
    pass
class R(L):
    def __index__(self):
        print('R.__index__')
        return 2
R.__mul__ = f
del R.__mul__
try:
    print(repr(L([1]) * R([2])))
except TypeError as e:
    print('TypeError', e)
