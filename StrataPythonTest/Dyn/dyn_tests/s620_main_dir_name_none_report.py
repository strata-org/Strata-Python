# An uncaught AttributeError on __main__ whose name is None: CPython's traceback printer computes no
# suggestion, so the module's __dir__ doesn't run.
def __dir__():
    print("module __dir__")
    return ["total"]
import __main__
raise AttributeError("x", name=None, obj=__main__)
