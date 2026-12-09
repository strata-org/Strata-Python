# An uncaught AttributeError on __main__, whose __dir__ is deleted: CPython's traceback printer
# lists the module's dict, which runs no code of the program.
def __dir__():
    print("module __dir__")
    return ["total"]
del __dir__
import __main__
__main__.totl
