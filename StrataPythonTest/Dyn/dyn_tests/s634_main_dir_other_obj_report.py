# An uncaught AttributeError on an instance while __main__ defines __dir__: CPython's traceback
# printer calls dir on the instance, not on the module.
def __dir__():
    print("module __dir__")
    return ["total"]
class A:
    pass
A().totl
