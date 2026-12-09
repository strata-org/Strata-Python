# An uncaught exception whose cause has __main__ as its argument, and __main__'s __file__ is an
# object: CPython's traceback printer prints the cause's str, the module's repr, which calls the
# repr of that __file__.
import __main__
class R:
    def __repr__(self):
        print("R.__repr__")
        return "R"
__file__ = R()
raise ValueError("v") from ValueError(__main__)
