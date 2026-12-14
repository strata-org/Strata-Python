# A list subclass whose __add__ was set and then deleted, and a subclass of it with no __radd__
# whose metaclass has __getattr__: CPython's number slot stays generic, so it reads R's __radd__
# through the metaclass's __getattr__. The class dicts no longer show it: a gap.
def f(self, o):
    return "f"
class GA(type):
    def __getattr__(cls, name):
        print("GA.__getattr__", name)
        raise AttributeError(name)
class L(list):
    pass
L.__add__ = f
del L.__add__
class R(L, metaclass=GA):
    pass
print(L([1]) + R([2]))
