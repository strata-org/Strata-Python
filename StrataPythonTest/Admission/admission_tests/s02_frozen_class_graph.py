# The class graph is fixed: no __class__, __bases__ or __mro__ write, at module level, in a
# function or in a generator expression (SHAPE-3).
class A:
    pass


class B:
    pass


a = A()
a.__class__ = B
setattr(A, "__mro__", ())


def promote(o):
    o.__class__ = A
    setattr(o, "__bases__", (B,))


later = (setattr(o, "__class__", B) for o in [a])
