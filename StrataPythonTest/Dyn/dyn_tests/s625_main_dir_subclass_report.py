# An uncaught exception of a subclass of AttributeError, on __main__: CPython's traceback printer
# computes a suggestion only for an exception whose class is exactly AttributeError, so the
# module's __dir__ doesn't run.
def __dir__():
    print("module __dir__")
    return ["total"]
import __main__
class E(AttributeError):
    pass
raise E("x", name="totl", obj=__main__)
