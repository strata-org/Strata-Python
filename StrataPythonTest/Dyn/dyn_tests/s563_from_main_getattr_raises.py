# from __main__ import x, with a module __getattr__ that raises RuntimeError: CPython's import raises it
def __getattr__(name):
    raise RuntimeError("getattr " + name)
x = 1
try:
    from __main__ import x
    print("imported", x)
except RuntimeError as e:
    print("RuntimeError", e)
