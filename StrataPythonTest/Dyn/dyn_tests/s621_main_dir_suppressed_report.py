# An AttributeError on __main__ that is only the suppressed context of the uncaught exception:
# CPython's traceback printer doesn't print it, so the module's __dir__ doesn't run.
def __dir__():
    print("module __dir__")
    return ["total"]
import __main__
try:
    __main__.totl
except AttributeError:
    raise ValueError("v") from None
