# An uncaught exception whose note is __main__, whose __name__ is an object: CPython's traceback
# printer prints the note's str, and the module's repr calls the repr of that __name__.
class X:
    def __repr__(self):
        print("X.__repr__")
        return "x"
import __main__
__name__ = X()
e = ValueError("v")
e.__notes__ = [__main__]
raise e
