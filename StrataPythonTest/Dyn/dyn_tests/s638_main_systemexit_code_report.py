# An uncaught SystemExit whose code is __main__, which lacks __name__: CPython's exit prints the
# code's str, and the module's repr calls the module's __getattr__ for __name__.
def __getattr__(name):
    print("module __getattr__", name)
    raise AttributeError(name)
import __main__
del __name__
e = SystemExit()
e.code = __main__
raise e
