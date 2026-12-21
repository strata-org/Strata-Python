# An uncaught SystemExit whose code is an object whose __str__ prints: CPython's exit prints the
# code's str, which runs __str__, so the semantics stops with a gap.
class X:
    def __str__(self):
        print("X.__str__")
        return "x"
e = SystemExit()
e.code = X()
raise e
