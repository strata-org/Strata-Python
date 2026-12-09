# Tries to import the adapters' module by its name.
import builtins
try:
    builtins.__import__("<model adapters>")
except ImportError:
    print("not importable")
