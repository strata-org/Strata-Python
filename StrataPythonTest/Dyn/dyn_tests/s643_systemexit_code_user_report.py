# An uncaught SystemExit whose code is an object whose __str__ prints: CPython's exit prints the
# code's str, which runs __str__. The semantics doesn't stop with a gap there yet, and the
# differential test compares no output of this run.
class X:
    def __str__(self):
        print("X.__str__")
        return "x"
e = SystemExit()
e.code = X()
raise e
