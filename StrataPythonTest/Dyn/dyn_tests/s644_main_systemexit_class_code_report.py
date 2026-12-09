# An uncaught instance of a subclass of SystemExit whose class attribute code is __main__, whose
# __name__ is an object: CPython's exit prints the code's str, and the module's repr calls the
# repr of that __name__.
import __main__
class X:
    def __repr__(self):
        print("X.__repr__")
        return "x"
__name__ = X()
class E(SystemExit):
    code = __main__
raise E(0)
