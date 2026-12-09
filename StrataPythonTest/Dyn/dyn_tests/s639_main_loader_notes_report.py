# An uncaught exception whose note is __main__, whose __loader__ is an object: the report prints
# the note's str, the module's repr, which calls L.__repr__ when the module has no __file__.
class L:
    def __repr__(self):
        print("L.__repr__")
        return "L"
import __main__
__loader__ = L()
e = ValueError("v")
e.__notes__ = [__main__]
raise e
