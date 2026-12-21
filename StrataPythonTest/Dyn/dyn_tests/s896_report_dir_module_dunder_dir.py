# The "Did you mean" suggestion of an uncaught AttributeError whose obj is a module: CPython's dir()
# calls the __dir__ that the module defines, which the trace doesn't run: the model stops with a gap.
import __main__
def __dir__():
    print("module __dir__ runs")
    return []
e = AttributeError("x")
e.name = "colour"
e.obj = __main__
raise e
