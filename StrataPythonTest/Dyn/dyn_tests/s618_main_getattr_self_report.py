# An uncaught NameError in a function whose local self is __main__, whose dict holds __getattr__:
# CPython's traceback printer checks hasattr(self, "total") for its suggestion, which runs the
# module's __getattr__.
def __getattr__(name):
    print("module __getattr__", name)
    raise AttributeError(name)
import __main__
def f(self):
    return total
f(__main__)
