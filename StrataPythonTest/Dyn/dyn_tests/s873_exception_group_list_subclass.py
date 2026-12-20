# ExceptionGroup with an instance of a subclass of list: with list's own __iter__ and __len__, its
# items are the exceptions; with an __iter__ of its own, which CPython calls, the model stops with a
# gap.
class L(list):
    pass
class L2(list):
    __iter__ = list.__iter__
    __len__ = list.__len__
print(repr(ExceptionGroup("g", L([ValueError(1)])).exceptions))
print(repr(ExceptionGroup("g", L2([ValueError(2)])).exceptions))
class L3(list):
    def __iter__(self):
        print("L3.__iter__")
        return iter([KeyError(3)])
print(repr(ExceptionGroup("g", L3([ValueError(1)])).exceptions))
