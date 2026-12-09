# An uncaught AttributeError without obj while __main__ defines __dir__: CPython's traceback
# printer computes no suggestion, but the semantics doesn't tell which object the error is about.
def __dir__():
    print("module __dir__")
    return ["total"]
raise AttributeError("x", name="totl")
