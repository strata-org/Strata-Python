# A namespace key whose hash is hash("__dict__") and whose __eq__ prints only in the dataclass call:
# the namespace copy compares it with the class's __dict__ descriptor, which the model doesn't hold.
import dataclasses
armed = False
class K:
    def __hash__(self):
        return hash("__dict__")
    def __eq__(self, o):
        if armed:
            print("eq", o)
        return self is o
C = type("C", (), {"__module__": __name__, K(): 1})
print("made")
armed = True
dataclasses.dataclass(C)
print("done")
