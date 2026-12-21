# An AttributeError on a classmethod: its __dict__ is a copy of some of its function's attributes,
# so the suggestion's dir() doesn't sort the function's str-subclass key, and runs no code of the
# program.
class S(str):
    def __lt__(self, o):
        print("S.__lt__ runs")
        return str.__lt__(self, o)
    def __gt__(self, o):
        print("S.__gt__ runs")
        return str.__gt__(self, o)
    __hash__ = str.__hash__
def f():
    pass
f.x = 0
f.__dict__[S("zz")] = 1
cm = classmethod(f)
print("before")
cm.colour
