# PyLate v0 doesn't model the AttributeError of a field that __init__ may not set, so the
# handler has no state and no rule is checked.
class A:
    def __init__(self, flag: bool) -> None:
        if flag:
            self.x = 1
        self.y = 0


a = A(False)
try:
    v = a.x
except AttributeError:
    v = "s"
w = v * 2
