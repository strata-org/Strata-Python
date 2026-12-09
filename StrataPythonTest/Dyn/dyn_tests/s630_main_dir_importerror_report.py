# An uncaught ImportError of the module __main__: CPython's traceback printer calls the module's
# __dir__ for its suggestion.
def __dir__():
    print("module __dir__")
    return ["x"]
e = ImportError("x", name="__main__")
e.name_from = "y"
raise e
