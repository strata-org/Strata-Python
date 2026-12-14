# A namespace key whose hash changes on its third call, in the namespace copy's insert, to
# hash("__weakref__"): CPython compares it with the copy's __weakref__, which the model doesn't hold.
import dataclasses
calls = 0
class S(str):
    def __hash__(self):
        global calls
        calls += 1
        if calls == 3:
            return hash("__weakref__")
        return str.__hash__(self)
    def __eq__(self, other):
        print("eq", str.__str__(self), other)
        return str.__eq__(self, other)
C = type("C", (), {"__module__": __name__, S("x"): 1})
print("made")
dataclasses.dataclass(C)
print("done", calls)
