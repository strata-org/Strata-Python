# The class graph is fixed after module initialization: no __class__ or __bases__ write in a
# function or a generator expression. At module level such a write is not modelled yet.
class A:
    pass


class B:
    pass


a = A()
a.__class__ = B


def promote(o):
    o.__class__ = A
    setattr(o, "__bases__", (B,))


later = (setattr(o, "__class__", B) for o in [a])
