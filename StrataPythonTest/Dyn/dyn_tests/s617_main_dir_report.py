# An uncaught AttributeError on __main__, whose dict holds __dir__: CPython's traceback printer calls
# dir(__main__) for its "Did you mean" suggestion, which runs the module's __dir__.
def __dir__():
    print("module __dir__")
    return ["total"]
import __main__
__main__.totl
