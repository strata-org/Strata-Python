# An uncaught ImportError of the module __main__, whose __spec__ is an object: CPython's traceback
# printer looks the module up for its suggestion, and reads the __spec__'s _initializing.
class S:
    @property
    def _initializing(self):
        print("S._initializing")
        return False
__spec__ = S()
e = ImportError("x", name="__main__")
e.name_from = "y"
raise e
