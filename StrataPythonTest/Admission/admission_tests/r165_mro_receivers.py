# __mro__ may be read only on a program class. On a builtin class, or on a value whose kind the
# syntax doesn't decide, the rules don't model it.
class P:
    pass


a = P.__mro__
b = int.__mro__


def f(x):
    return x.__mro__
