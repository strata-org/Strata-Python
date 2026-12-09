# An AttributeError on __main__ that is a member of an exception group in the uncaught exception's
# context: CPython's traceback printer prints the group's members, and the suggestion for that
# member runs the module's __dir__.
def __dir__():
    print("module __dir__")
    return ["total"]
import __main__
try:
    __main__.totl
except AttributeError as e:
    err = e
try:
    raise ExceptionGroup("g", [err])
except ExceptionGroup:
    raise ValueError("v")
