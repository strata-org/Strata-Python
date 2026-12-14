# A namespace key whose hash is hash("__dict__") and whose class gains a printing __eq__ from a
# later key's __hash__ during the namespace copy: CPython then compares it with __dict__.
import dataclasses
class S(str):
    def __hash__(self):
        return hash("__dict__")
def eq(self, o):
    print("eq", str.__str__(self), o)
    return str.__eq__(self, o)
go = False
class T(str):
    def __hash__(self):
        if go:
            S.__eq__ = eq
        return str.__hash__(self)
C = type("C", (), {"__module__": __name__, S("x"): 1, T("y"): 2})
go = True
print("made")
dataclasses.dataclass(C)
print("done")
