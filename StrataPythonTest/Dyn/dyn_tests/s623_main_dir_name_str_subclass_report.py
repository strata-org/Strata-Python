# An uncaught AttributeError on __main__ whose name is an instance of a subclass of str: CPython's
# traceback printer computes no suggestion, so the module's __dir__ doesn't run.
def __dir__():
    print("module __dir__")
    return ["total"]
import __main__
class S(str):
    pass
raise AttributeError("x", name=S("totl"), obj=__main__)
