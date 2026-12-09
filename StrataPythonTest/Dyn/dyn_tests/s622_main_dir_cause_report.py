# An AttributeError on __main__ that is the cause of the uncaught exception: CPython's traceback
# printer prints the cause, and its suggestion runs the module's __dir__.
def __dir__():
    print("module __dir__")
    return ["total"]
import __main__
try:
    raise AttributeError("x", name="totl", obj=__main__)
except AttributeError as e:
    raise ValueError("v") from e
