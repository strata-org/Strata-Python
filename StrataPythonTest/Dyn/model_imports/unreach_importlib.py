# Tries to import the adapters' module by importlib, by its name.
import importlib
try:
    importlib.import_module("<model adapters>")
except ImportError:
    print("not importable")
