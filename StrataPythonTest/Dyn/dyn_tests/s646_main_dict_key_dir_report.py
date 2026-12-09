# An uncaught AttributeError of __main__ whose dict holds the key K("__dir__"), whose __eq__
# raises: CPython's dir() of the module for the "Did you mean" suggestion calls that __eq__, so
# the tracer must compare no such key itself.
import __main__ as m

class K(str):
    __hash__ = str.__hash__
    def __eq__(self, other):
        raise ValueError("comparing the module key")

setattr(m, K("__dir__"), lambda: ["total"])
print("before")
m.totl
