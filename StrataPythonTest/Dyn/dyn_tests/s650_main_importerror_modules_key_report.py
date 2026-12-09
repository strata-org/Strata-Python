# An uncaught ImportError with name and name_from while sys.modules holds the key K("foo"), whose
# __eq__ raises, and __main__ defines __getattr__: the tracer must compare no such key itself when
# it looks up the ImportError's module in sys.modules.
import sys

def __getattr__(name):
    return 1

class K(str):
    __hash__ = str.__hash__
    def __eq__(self, other):
        raise ValueError("comparing the sys.modules key")

sys.modules[K("foo")] = 1
e = ImportError("no bar", name="foo")
e.name_from = "bar"
print("before")
raise e
