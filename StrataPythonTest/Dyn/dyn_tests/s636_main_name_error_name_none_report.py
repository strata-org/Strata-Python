# An uncaught NameError whose name is None, raised in a function whose local self is __main__:
# CPython's traceback printer computes no suggestion, so the module's __getattr__ doesn't run.
def __getattr__(name):
    print("module __getattr__", name)
    raise AttributeError(name)
import __main__
def f(self):
    raise NameError("m", name=None)
f(__main__)
