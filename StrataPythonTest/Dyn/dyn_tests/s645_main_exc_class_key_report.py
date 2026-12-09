# An uncaught exception whose class namespace holds a key of a subclass of str whose __eq__ raises,
# while __main__ defines __dir__: CPython's lookup of __notes__ calls that __eq__ and ignores its
# error, so the tracer must compare no such key itself.
import __main__

def __dir__():
    return []

class K(str):
    __hash__ = str.__hash__
    def __eq__(self, other):
        raise ValueError("comparing the note key")

E = type("E", (ValueError,), {"__module__": __name__, K("__notes__"): []})
print("before")
raise E("ordinary")
