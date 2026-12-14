# The namespace copy reads each key of a snapshot of the class's keys: a key that a __hash__
# deletes from the class meanwhile raises KeyError when the copy reads it.
import dataclasses

class S(str):
    def __hash__(self):
        print("hash", str.__str__(self))
        if C is not None and hasattr(C, "y"):
            del C.y
        return str.__hash__(self)

C = None
C = type("C", (), {"__module__": __name__, S("x"): 1, "y": 2})
print("made")
try:
    dataclasses.dataclass(C)
except KeyError as e:
    print("KeyError", e)
print("done")
