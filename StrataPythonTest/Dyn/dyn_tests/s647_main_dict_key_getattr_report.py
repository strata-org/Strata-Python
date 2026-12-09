# An uncaught NameError while the dict of __main__ holds the key K("__getattr__"), whose __eq__
# raises: the tracer must compare no such key itself when it checks for a module __getattr__.
import __main__ as m

class K(str):
    __hash__ = str.__hash__
    def __eq__(self, other):
        raise ValueError("comparing the module key")

setattr(m, K("__getattr__"), lambda name: 1)
print("before")
totl
