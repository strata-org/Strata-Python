# from __main__ import x, with a module __getattr__: CPython's IMPORT_NAME looks up __path__ on the module
def __getattr__(name):
    print("getattr", name)
    raise AttributeError(name)
x = 1
from __main__ import x
print(x)
