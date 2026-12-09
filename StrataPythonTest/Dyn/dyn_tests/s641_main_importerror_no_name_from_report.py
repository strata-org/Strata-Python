# An uncaught ImportError of the module __main__ without name_from: CPython's traceback printer
# computes no suggestion, so the module's __dir__ doesn't run.
def __dir__():
    print("module __dir__")
    return ["x"]
raise ImportError("x", name="__main__")
