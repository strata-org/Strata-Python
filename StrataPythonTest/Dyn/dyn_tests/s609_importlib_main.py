# importlib.import_module("__main__") stops with a gap.
import importlib
m = importlib.import_module("__main__")
print(hasattr(m, "helper"))
